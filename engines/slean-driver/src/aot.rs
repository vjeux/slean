//! `slean build --aot`: native code for the workspace's packages, compiled ahead of time by
//! slean-ir (Cranelift) and linked into one shared library that slean loads while it is up to
//! date.
//!
//! Each module's object is `<pkg>/.lake/build/slean/<Module>.o`, next to its trace
//! `<Module>.o.trace`: what it was compiled from (spec 015 FR7), its module's IR (Lake's
//! `.ir.hash`), the compiler, and every question the compilation asked about a declaration, with a
//! hash of the answers ([`Reads`]): of a declaration it only calls the signature, of one whose code
//! it took the body too. While the answers are the same the object is kept (early cutoff, as for
//! oleans). The library
//! `<root>/.lake/build/slean/lib<root>.slean.so` holds every object (and the Lake modules
//! packages import, which `lean` does not link); its `manifest.toml` lists each module's IR
//! hash and is written next to every participating package's library, so slean finds it from
//! any of their library directories and loads it only while every hash is current. Lake's own
//! directories are never written.

use serde_json::{Value, json};
use slean_base::sync::{Arc, Mutex};
use slean_ir::fileenv::{FileEnv, ModuleInfo};
use slean_ir::jit::JitEnv;
use slean_ir::jit::aot;
use slean_ir::jit::reads::{Answer, Question, Reads, answer, module_answer};
use slean_ir::name::{Comp, Name};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// spec 015, spec 031 FR84: the workspace as the AOT library sees it, once slean's `lake build`
/// (slean-lake, the one Lake) built it: its packages as its manifest lists them (the root first:
/// `slean_pack::cdn::install::packages`), each package module whose IR is in its library directory (a
/// module's `.ir`, else, outside the module system, its `.olean`), and the toolchain's sysroot.
pub struct AotWorkspace {
    pub packages: Vec<AotPackage>,
    pub modules: Vec<AotModule>,
    pub sysroot: PathBuf,
}

/// A package of an [`AotWorkspace`]: its name (as the root's library is named) and its build and
/// library directories.
pub struct AotPackage {
    pub name: String,
    pub build_dir: PathBuf,
    pub lib_dir: PathBuf,
}

/// A package module of an [`AotWorkspace`]: its name, its package and its IR's file.
pub struct AotModule {
    pub name: Name,
    pub pkg: usize,
    pub ir: PathBuf,
}

impl AotWorkspace {
    /// The workspace at `dir`, its packages' library directories scanned for their modules'
    /// IR, with the toolchain `sysroot`.
    pub fn scan(dir: &Path, sysroot: &Path) -> Result<AotWorkspace, String> {
        let listed = slean_pack::cdn::install::packages(dir)?;
        let mut packages = Vec::new();
        let mut modules = Vec::new();
        for (name, build_dir) in listed {
            let lib_dir = build_dir.join("lib").join("lean");
            let pkg = packages.len();
            let found = crate::aot_scan::module_ir_files(&lib_dir);
            let mut names: Vec<String> = found.keys().cloned().collect();
            names.sort();
            for stem in names {
                let ir = found[&stem].clone();
                let name = Name::from_comps(stem.split('/').map(|c| Comp::Str(c.into())).collect());
                modules.push(AotModule { name, pkg, ir });
            }
            packages.push(AotPackage {
                name,
                build_dir,
                lib_dir,
            });
        }
        if packages.is_empty() {
            return Err(format!("{}: no workspace", dir.display()));
        }
        Ok(AotWorkspace {
            packages,
            modules,
            sysroot: sysroot.to_path_buf(),
        })
    }

    /// The packages' library directories, the root's first (`Workspace.leanPath`).
    fn lean_path(&self) -> Vec<PathBuf> {
        self.packages.iter().map(|p| p.lib_dir.clone()).collect()
    }
}

/// What `slean build --aot` did.
pub struct AotReport {
    pub modules: usize,
    pub compiled: usize,
    pub lib: PathBuf,
    pub linked: bool,
}

/// A name as JSON, exactly: string components as strings, numeric ones as numbers.
fn name_json(n: &Name) -> Value {
    Value::Array(
        n.comps()
            .iter()
            .map(|c| match c {
                Comp::Str(s) => Value::from(&**s),
                Comp::Num(i) => Value::from(*i),
            })
            .collect(),
    )
}

fn name_of_json(v: &Value) -> Option<Name> {
    v.as_array()?
        .iter()
        .map(|c| match c {
            Value::String(s) => Some(Comp::Str(s.as_str().into())),
            Value::Number(n) => n.as_u64().map(Comp::Num),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
        .map(Name::from_comps)
}

/// A module to compile: what it is, its IR file, its object and the object's trace.
struct Unit {
    info: Arc<ModuleInfo>,
    ir: PathBuf,
    /// [`aot::ir_hash`], which loading compares ([`aot::note_import`]).
    ir_hash: String,
    /// [`aot::module_key`], which the next update compares first ([`up_to_date`]).
    key: String,
    /// [`module_answer`], as a trace holds it.
    module: String,
    obj: PathBuf,
    trace: PathBuf,
}

/// The modules of `env` to compile: the plan's (`by_name`), and Lake's that they import, which
/// `lean` does not link.
fn units_of(
    plan: &AotWorkspace,
    by_name: &HashMap<Name, (usize, PathBuf)>,
    env: &FileEnv,
    core_lib: &Path,
) -> Result<Vec<Unit>, String> {
    let lake = Name::from_dotted("Lake");
    let mut units = Vec::new();
    for info in env.module_infos()? {
        let (ir, dir) = if let Some((i, ir)) = by_name.get(&info.name) {
            let pkg = &plan.packages[plan.modules[*i].pkg];
            (ir.clone(), pkg.build_dir.join("slean"))
        } else if info.package.is_none() && lake.is_prefix_of(&info.name) {
            let ir = core_lib.join(module_path(&info.name, "ir"));
            (ir, root_dir(plan).join("core"))
        } else {
            continue;
        };
        let file = info.name.to_string();
        units.push(Unit {
            obj: dir.join(format!("{file}.o")),
            trace: dir.join(format!("{file}.o.trace")),
            ir_hash: aot::ir_hash(&ir)?,
            key: aot::module_key(&ir)?,
            module: format!("{:032x}", module_answer(&info)),
            ir,
            info: Arc::new(info),
        });
    }
    Ok(units)
}

fn module_path(m: &Name, ext: &str) -> PathBuf {
    let mut p = PathBuf::new();
    for c in m.comps() {
        match c {
            Comp::Str(s) => p.push(&**s),
            Comp::Num(i) => p.push(i.to_string()),
        }
    }
    p.set_extension(ext);
    p
}

fn with_suffix(p: &Path, suffix: &str) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push(suffix);
    PathBuf::from(s)
}

/// An object's trace: what it was compiled from. `ir` is the hash of its module's IR, `module`
/// [`module_answer`]'s of the module, `reads` what its compilation asked (each name under the label
/// of the question asked of it).
fn trace_json(ir: &str, module: &str, compiler: &str, reads: &Reads) -> Value {
    let mut asked: HashMap<&str, Vec<Value>> = HashMap::new();
    for (n, q) in &reads.questions {
        asked.entry(label(*q)).or_default().push(name_json(n));
    }
    json!({
        "ir": ir,
        "module": module,
        "compiler": compiler,
        "version": aot::VERSION,
        "asked": asked,
        "answers": format!("{:032x}", reads.answers),
    })
}

/// What the compilation asked, by the trace of an object compiled from the module and by the
/// compiler given; `None` if the trace is another's or unreadable.
fn trace_reads(trace: &Value, ir: &str, module: &str, compiler: &str) -> Option<Reads> {
    let is = |field: &str, v: &str| trace.get(field).and_then(Value::as_str) == Some(v);
    if !(is("ir", ir) && is("module", module) && is("compiler", compiler)) {
        return None;
    }
    let mut questions = BTreeSet::new();
    for (q, names) in trace.get("asked")?.as_object()? {
        let q = QUESTIONS.into_iter().find(|k| label(*k) == q)?;
        for n in names.as_array()? {
            questions.insert((name_of_json(n)?, q));
        }
    }
    let answers = u128::from_str_radix(trace.get("answers")?.as_str()?, 16).ok()?;
    Some(Reads { questions, answers })
}

const QUESTIONS: [Question; 3] = [Question::Signature, Question::Body, Question::Facts];

/// A question's name in a trace.
fn label(q: Question) -> &'static str {
    match q {
        Question::Signature => "signature",
        Question::Body => "body",
        Question::Facts => "facts",
    }
}

/// At startup, with `SLEAN_AOT=1`: notes the package library directories of `LEAN_PATH` that have an
/// ahead-of-time library ([`aot::register`]: one `stat` each). A library is loaded only once modules of it are
/// imported and all of those are current ([`note_import`], [`aot::ensure_loaded`]), so every
/// result is the interpreter's (spec 015 FR1); `SLEAN_LOG=aot` says what was decided.
pub fn load_from_env() {
    let Some(lp) = std::env::var_os("LEAN_PATH") else {
        return;
    };
    let dirs: Vec<PathBuf> = std::env::split_paths(&lp).collect();
    aot::register(&dirs);
}

/// The import hook: called with each module an import reads, as it is read.
pub fn note_import(m: &slean_olean_abi::externs::ModuleRead<'_>) {
    aot::note_import(m.olean, m.module, m.loads);
}

/// spec 015 FR4: the packages' native code as a process that runs Lean code takes it: the package
/// library directories of `LEAN_PATH` noted ([`load_from_env`]), and each imported module noted as
/// it is read ([`note_import`]). In a process running sessions too (a lake worker, the session
/// server, `lake build`'s own: spec 044 OQ1), where each session runs a package module's `[init]`
/// declarations itself and object code reads package constants through the session.
pub fn set_up() {
    load_from_env();
    slean_olean_abi::externs::set_module_read_hook(note_import);
    slean_olean_abi::externs::set_region_library_hook(load_region_libraries);
}

/// spec 043 FR10: the libraries a snapshot's closures sit in (`--incr-load`, read instead of
/// importing), loaded as the import that saved it loaded them: those of [`load_from_env`]'s
/// directories, taken as decided ([`aot::note_libraries`], as import images were: the snapshot's
/// library table names the files of the import that saved it, and its users key it by those
/// modules) and loaded now, still checked for their compiler and seal ([`aot::ensure_loaded`]).
fn load_region_libraries(files: &[&Path]) {
    aot::note_libraries(files);
    let _ = aot::ensure_loaded();
}

/// The base library and the overlay (spec 015 FR7): the base holds every object as of its last
/// full link, and the overlay holds only the objects that changed since. An edit then relinks
/// only the small overlay. The base, whose identity import images key on, stays until the
/// overlay grows past [`overlay_limit`].
fn overlay_path(root_dir: &Path, root_name: &str) -> PathBuf {
    root_dir.join(format!(
        "lib{root_name}.overlay.slean{}",
        std::env::consts::DLL_SUFFIX
    ))
}

/// The overlay's index next to each package's [`aot::LIBRARY_FILE`], read by slean-ir's loader:
/// the overlay's members of that package and the IR hashes they were compiled from.
const OVERLAY_INDEX: &str = "library.overlay";

/// More changed objects than this relink the base instead of the overlay.
fn overlay_limit(objects: usize) -> usize {
    (objects / 10).max(64)
}

/// What a link trace records of an object: its IR file, its module when the object was last found
/// current ([`aot::module_key`]) and the digest of its trace, which names the object.
type LinkEntry = (PathBuf, String, String);

/// Whether `a` and `b` are the same objects, whatever their modules' keys: a module whose `.olean`
/// alone changed (a theorem's, a comment's edit) keeps its object.
fn same_objects(a: &HashMap<PathBuf, LinkEntry>, b: &HashMap<PathBuf, LinkEntry>) -> bool {
    a.len() == b.len() && a.iter().all(|(o, e)| same_object(b.get(o), e))
}

fn same_object(a: Option<&LinkEntry>, b: &LinkEntry) -> bool {
    a.is_some_and(|a| a.2 == b.2)
}

/// Writes `contents` to `path` unless it holds them.
fn write_changed(path: &Path, contents: &str) -> Result<(), String> {
    if std::fs::read_to_string(path).is_ok_and(|had| had == contents) {
        return Ok(());
    }
    std::fs::write(path, contents).map_err(|e| format!("{}: {e}", path.display()))
}

/// A link trace: the compiler, then one line `<object>\t<IR file>\t<module>\t<trace digest>`
/// per object, sorted.
fn link_trace_contents<'a>(
    compiler: &str,
    members: impl Iterator<Item = (&'a PathBuf, &'a LinkEntry)>,
) -> String {
    let mut lines: Vec<String> = members
        .map(|(obj, (ir, h, d))| format!("{}\t{}\t{h}\t{d}", obj.display(), ir.display()))
        .collect();
    lines.sort();
    format!("compiler {compiler}\n{}\n", lines.join("\n"))
}

/// A link trace's objects, if it was written by `compiler` in the current format.
fn read_link_trace(path: &Path, compiler: &str) -> Option<HashMap<PathBuf, LinkEntry>> {
    let trace = std::fs::read_to_string(path).ok()?;
    let mut lines = trace.lines();
    if lines.next()? != format!("compiler {compiler}") {
        return None;
    }
    let mut members = HashMap::new();
    for l in lines.filter(|l| !l.is_empty()) {
        let mut parts = l.split('\t');
        let (obj, ir, h, d) = (parts.next()?, parts.next()?, parts.next()?, parts.next()?);
        members.insert(
            PathBuf::from(obj),
            (PathBuf::from(ir), h.to_string(), d.to_string()),
        );
    }
    Some(members)
}

/// The digest of an object's trace: it changes whenever the object is recompiled differently.
fn trace_digest(trace: &Path) -> String {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    std::fs::read(trace).unwrap_or_default().hash(&mut h);
    format!("{:016x}", h.finish())
}

/// How the objects get into the libraries.
#[derive(Debug, PartialEq)]
enum Link {
    /// Relink the base with every object; no overlay.
    Full,
    /// The base has every object as it is now; no overlay.
    BaseOnly,
    /// The base stays; the overlay holds these objects (indices), the ones the base lacks or
    /// holds in another version.
    Overlay(Vec<usize>),
}

/// The link to do, given the base's trace (none: missing, another compiler or format) and each
/// object as it is now.
fn plan_link(base: Option<&HashMap<PathBuf, LinkEntry>>, objects: &[(PathBuf, LinkEntry)]) -> Link {
    let Some(base) = base else {
        return Link::Full;
    };
    let changed: Vec<usize> = (0..objects.len())
        .filter(|&i| !same_object(base.get(&objects[i].0), &objects[i].1))
        .collect();
    if changed.is_empty() {
        Link::BaseOnly
    } else if changed.len() > overlay_limit(objects.len()) {
        Link::Full
    } else {
        Link::Overlay(changed)
    }
}

fn remove_if_exists(p: &Path) -> Result<(), String> {
    match std::fs::remove_file(p) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("{}: {e}", p.display())),
    }
}

/// Whether everything is up to date without loading any IR: the libraries, their link traces
/// and the loading files exist, the compiler is the same, and every plan module (and every other
/// member, Lake's) is what it was when its object in the overlay, else the base, was last found
/// current. Then every answer an object's compilation got is unchanged too: they come from the
/// modules' files.
fn up_to_date(
    plan: &AotWorkspace,
    by_name: &HashMap<Name, (usize, PathBuf)>,
    lib: &Path,
    overlay: &Path,
    compiler: &str,
) -> Option<AotReport> {
    let mut members = read_link_trace(&with_suffix(lib, ".trace"), compiler)?;
    if !lib.is_file() {
        return None;
    }
    let mut in_overlay = HashSet::new();
    if let Some(over) = read_link_trace(&with_suffix(overlay, ".trace"), compiler)
        && !over.is_empty()
    {
        if !overlay.is_file() {
            return None;
        }
        for (obj, e) in over {
            in_overlay.insert(obj.clone());
            members.insert(obj, e);
        }
    }
    let mut dirs = HashSet::new();
    let mut overlay_dirs = HashSet::new();
    for (name, (i, ir)) in by_name {
        let m = &plan.modules[*i];
        let dir = plan.packages[m.pkg].build_dir.join("slean");
        let obj = dir.join(format!("{name}.o"));
        let (recorded_ir, h, _) = members.remove(&obj)?;
        if recorded_ir != *ir || aot::module_key(ir).ok()? != h || !obj.is_file() {
            return None;
        }
        if in_overlay.contains(&obj) {
            overlay_dirs.insert(dir.clone());
        }
        dirs.insert(dir);
    }
    // The rest are Lake's modules, hashed by contents.
    let n = by_name.len() + members.len();
    for (obj, (ir, h, _)) in members {
        if aot::module_key(&ir).ok()? != h || !obj.is_file() {
            return None;
        }
    }
    if dirs.iter().any(|d| !d.join(aot::LIBRARY_FILE).is_file())
        || overlay_dirs
            .iter()
            .any(|d| !d.join(OVERLAY_INDEX).is_file())
    {
        return None;
    }
    Some(AotReport {
        modules: n,
        compiled: 0,
        lib: lib.to_path_buf(),
        linked: false,
    })
}

/// The directory of the root package's library, trace and manifest, and of the background
/// update's generation, lock and log.
pub fn root_dir(plan: &AotWorkspace) -> PathBuf {
    plan.packages[0].build_dir.join("slean")
}

/// What a superseded update returns: a newer build started its own.
pub const SUPERSEDED: &str = "superseded by a newer build";

fn read_generation(dir: &Path) -> u64 {
    std::fs::read_to_string(dir.join("aot.gen"))
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(0)
}

/// The next update generation, recorded in `aot.gen` (by a rename): an update of an older
/// generation stops at its next checkpoint (spec 015 FR7).
pub fn next_generation(dir: &Path) -> Result<u64, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let g = read_generation(dir) + 1;
    let tmp = dir.join(format!("aot.gen.tmp{}", std::process::id()));
    std::fs::write(&tmp, format!("{g}\n")).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let file = dir.join("aot.gen");
    std::fs::rename(&tmp, &file).map_err(|e| format!("{}: {e}", file.display()))?;
    Ok(g)
}

/// Holds `aot.lock` (an exclusive lock, released when the file is dropped or the process
/// ends): one library update at a time.
pub fn lock(dir: &Path) -> Result<std::fs::File, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let path = dir.join("aot.lock");
    let f = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    f.lock().map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(f)
}

/// Starts the library update in the background (`slean build --aot-update <generation>`,
/// detached, its output appended to `aot.log`) and returns its generation: the build does not
/// wait for it (spec 015 FR7).
pub fn spawn_update(
    plan: &AotWorkspace,
    dir: &Path,
    jobs: usize,
    targets: &[String],
) -> Result<u64, String> {
    let root = root_dir(plan);
    let generation = next_generation(&root)?;
    spawn_update_at(&root, dir, jobs, targets, generation)?;
    Ok(generation)
}

/// Whether a library update holds the lock of the root package's directory `root` ([`lock`]).
fn update_running(root: &Path) -> bool {
    let Ok(f) = std::fs::OpenOptions::new()
        .write(true)
        .open(root.join("aot.lock"))
    else {
        return false;
    };
    matches!(f.try_lock(), Err(std::fs::TryLockError::WouldBlock))
}

/// spec 015 FR37: the root package directory ([`root_dir`]) and generation of the update slean's
/// `lake` starts for the workspace at `dir` ([`auto_update`]): none when the workspace has no
/// dependency (nothing it did not build itself: `slean build` makes its library, FR7) or an update
/// is running (it finishes; a later command starts the next). The generation is the current one:
/// a newer `slean build` still supersedes it, and it supersedes nothing.
fn auto_update_plan(dir: &Path) -> Option<(PathBuf, u64)> {
    let packages = slean_pack::cdn::install::packages(dir).ok()?;
    if packages.len() < 2 {
        return None;
    }
    let root = packages[0].1.join("slean");
    if update_running(&root) {
        return None;
    }
    Some((root.clone(), read_generation(&root)))
}

/// spec 015 FR37 (vjeux, Dec 18 2026: "Yes, enable auto-AOT via lake"): what slean's `lake` does
/// for the workspace at `dir` after a command that leaves its imports built or fetched (`lake
/// build`, `lake exe` such as Mathlib's `cache get`, `lake setup-file`, and `lake serve` as it
/// starts): the library update started in the background, at the lowest priority
/// ([`auto_update_plan`] says when). Never waits and never fails the command: the update's errors
/// are its log's. `lean` itself never writes a library. Nothing unless `SLEAN_AOT=1` asks for the
/// library (DEC-6: with default settings a workspace's library ran code from before an edit).
pub fn auto_update(dir: &Path) {
    if !aot::asked_for() {
        return;
    }
    let Some((root, generation)) = auto_update_plan(dir) else {
        return;
    };
    let jobs = crate::build_cli::default_jobs();
    if let Err(e) = spawn_update_at(&root, dir, jobs, &[], generation)
        && let Some(t) = slean_base::log("aot")
    {
        t.write(&format!("slean: aot: {e}\n"));
    }
}

/// [`spawn_update`]'s process for the root package directory `root`, at `generation`.
fn spawn_update_at(
    root: &Path,
    dir: &Path,
    jobs: usize,
    targets: &[String],
    generation: u64,
) -> Result<(), String> {
    std::fs::create_dir_all(root).map_err(|e| format!("{}: {e}", root.display()))?;
    let log_path = root.join("aot.log");
    let log = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&log_path)
        .map_err(|e| format!("{}: {e}", log_path.display()))?;
    let exe = std::env::current_exe().map_err(|e| format!("the slean executable: {e}"))?;
    let mut cmd = std::process::Command::new(exe);
    // As `lean`, whatever this process runs as (`lake`, through a link to the multi-call binary).
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.arg0("lean");
    }
    cmd.arg("build")
        .arg("--aot-update")
        .arg(generation.to_string())
        .arg("-d")
        .arg(dir)
        .arg("-j")
        .arg(jobs.to_string())
        .args(targets)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(log);
    // Its own process group: an interrupt of the build does not stop it.
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        const CREATE_NEW_PROCESS_GROUP: u32 = 0x0000_0200;
        cmd.creation_flags(CREATE_NEW_PROCESS_GROUP);
    }
    cmd.spawn()
        .map_err(|e| format!("starting the background update: {e}"))?;
    Ok(())
}

/// The background update of generation `generation`: waits for any earlier update, then
/// builds the library unless a newer build superseded it ([`SUPERSEDED`]).
pub fn update(plan: &AotWorkspace, generation: u64) -> Result<AotReport, String> {
    // In the background: at the lowest priority, which its threads and the linker inherit
    // (spec 015 FR7, FR37), so that it never slows what the user runs.
    let _ = slean_rt::uv::sys::setpriority(0, 19);
    let root = root_dir(plan);
    // Its starter made the directory: gone, the workspace was cleaned since (`lake clean`), and
    // the update stops rather than make it again.
    if !root.is_dir() {
        return Err(format!(
            "{}: removed since the update started",
            root.display()
        ));
    }
    let _lock = lock(&root)?;
    let superseded = || read_generation(&root) > generation;
    if superseded() {
        return Err(SUPERSEDED.to_string());
    }
    build_with(plan, &superseded)
}

/// Compiles the package modules of `plan` that are out of date and links the library, in the
/// foreground (`slean build --aot`): after any background update, and stopping it.
pub fn build(plan: &AotWorkspace) -> Result<AotReport, String> {
    let root = root_dir(plan);
    next_generation(&root)?;
    let _lock = lock(&root)?;
    build_with(plan, &|| false)
}

/// [`build`] with a cancellation check, consulted before each object, the link and the
/// manifests (nothing is replaced once it says so).
fn build_with(
    plan: &AotWorkspace,
    cancelled: &(dyn Fn() -> bool + Sync),
) -> Result<AotReport, String> {
    // slean-ir builds Lean objects for literals while compiling.
    slean_ir::abi::initialize_runtime_module()?;
    let compiler = aot::compiler_key();
    let core_lib = plan.sysroot.join("lib").join("lean");
    let mut search = plan.lean_path();
    search.push(core_lib.clone());
    // The plan's modules of packages (not Lean's own, bootstrap packages), with the file
    // holding their IR: a module's `.ir`, else (not in the module system) its `.olean`.
    let mut by_name: HashMap<Name, (usize, PathBuf)> = HashMap::new();
    for (i, m) in plan.modules.iter().enumerate() {
        by_name.insert(m.name.clone(), (i, m.ir.clone()));
    }
    if by_name.is_empty() {
        return Err("no package module with IR to compile".to_string());
    }
    let root_dir = plan.packages[0].build_dir.join("slean");
    let root_name = plan.packages[0].name.replace(['/', '\\'], "_");
    let lib = root_dir.join(format!(
        "lib{root_name}.slean{}",
        std::env::consts::DLL_SUFFIX
    ));
    if let Some(report) = up_to_date(
        plan,
        &by_name,
        &lib,
        &overlay_path(&root_dir, &root_name),
        &compiler,
    ) {
        return Ok(report);
    }
    let mut roots: Vec<Name> = by_name.keys().cloned().collect();
    roots.sort();
    let (env, units) = loop {
        if cancelled() {
            return Err(SUPERSEDED.to_string());
        }
        let env = Arc::new(FileEnv::open_modules(&roots, &search)?);
        let units = units_of(plan, &by_name, &env, &core_lib)?;
        // A module built again while this read it: its hashes are of files the environment did not
        // read, and its old code would count as current.
        if env.rebuilt().is_none() {
            break (env, units);
        }
    };
    let jit_env: Arc<dyn JitEnv> = env;
    let mut pkg_dirs: Vec<PathBuf> = vec![root_dir.clone()];
    for u in units.iter().filter(|u| by_name.contains_key(&u.info.name)) {
        let dir = u.obj.parent().ok_or("no directory")?;
        if !pkg_dirs.iter().any(|d| d == dir) {
            pkg_dirs.push(dir.to_path_buf());
        }
    }
    // Up to date: the object exists, compiled from this module by this compiler, and every question
    // its compilation asked has the same answer now.
    let recorded: Vec<Option<Reads>> = units
        .iter()
        .map(|u| {
            if !u.obj.is_file() {
                return None;
            }
            let t: Value = serde_json::from_str(&std::fs::read_to_string(&u.trace).ok()?).ok()?;
            trace_reads(&t, &u.ir_hash, &u.module, &compiler)
        })
        .collect();
    let asked: HashSet<&(Name, Question)> = recorded
        .iter()
        .flatten()
        .flat_map(|r| &r.questions)
        .collect();
    // spec 010 FR58: on the threads the process's budget lends (`-j`, else `LEAN_NUM_THREADS`,
    // else the processors).
    let asked: Vec<&(Name, Question)> = asked.into_iter().collect();
    let answers: HashMap<(&Name, Question), Answer> =
        slean_base::concurrency::par_map(asked.len(), |k| {
            let (n, q) = asked[k];
            ((n, *q), answer(&*jit_env, n, *q))
        })
        .into_iter()
        .collect();
    let holds = |r: &Reads| r.hold(|n, q| answers[&(n, q)]);
    let stale: Vec<usize> = (0..units.len())
        .filter(|&i| !recorded[i].as_ref().is_some_and(holds))
        .collect();
    let errors = Mutex::new(Vec::new());
    slean_base::concurrency::par_for(stale.len(), |k| {
        let i = stale[k];
        {
            if cancelled() {
                errors.lock().unwrap().push(SUPERSEDED.to_string());
                return;
            }
            let u = &units[i];
            let r = (|| -> Result<(), String> {
                let dir = u.obj.parent().ok_or("no directory")?;
                std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
                let tmp = with_suffix(&u.obj, &format!(".tmp{}", std::process::id()));
                let stats = slean_base::panic::catching(|| {
                    aot::compile_module(jit_env.clone(), u.info.clone(), &tmp)
                })
                .map_err(|_| "the compiler panicked".to_string())??;
                std::fs::rename(&tmp, &u.obj).map_err(|e| format!("{}: {e}", u.obj.display()))?;
                let trace = trace_json(&u.ir_hash, &u.module, &compiler, &stats.reads);
                std::fs::write(&u.trace, trace.to_string())
                    .map_err(|e| format!("{}: {e}", u.trace.display()))
            })();
            if let Err(e) = r {
                errors.lock().unwrap().push(format!("{}: {e}", u.info.name));
            }
        }
    });
    let errors = errors.into_inner().unwrap();
    if cancelled() || errors.iter().any(|e| e == SUPERSEDED) {
        return Err(SUPERSEDED.to_string());
    }
    if !errors.is_empty() {
        return Err(format!(
            "{} of {} modules failed to compile:\n{}",
            errors.len(),
            stale.len(),
            errors.join("\n")
        ));
    }
    // The libraries (spec 015 FR7): the base relinked in full when it is missing, when it
    // was built by another compiler, or when too many objects changed; otherwise only the
    // overlay, with the objects that differ from the base's.
    let overlay = overlay_path(&root_dir, &root_name);
    let base_trace_path = with_suffix(&lib, ".trace");
    let overlay_trace_path = with_suffix(&overlay, ".trace");
    let objects: Vec<(PathBuf, LinkEntry)> = units
        .iter()
        .map(|u| {
            let digest = trace_digest(&u.trace);
            (u.obj.clone(), (u.ir.clone(), u.key.clone(), digest))
        })
        .collect();
    let base = read_link_trace(&base_trace_path, &compiler).filter(|_| lib.is_file());
    let link = plan_link(base.as_ref(), &objects);
    if cancelled() {
        return Err(SUPERSEDED.to_string());
    }
    std::fs::create_dir_all(&root_dir).map_err(|e| format!("{}: {e}", root_dir.display()))?;
    let index_of = |dir: &Path, members: &dyn Fn(usize) -> bool, lib: &Path| aot::LibraryIndex {
        lib: lib.to_path_buf(),
        compiler: compiler.clone(),
        members: units
            .iter()
            .enumerate()
            .filter(|(i, u)| u.obj.parent() == Some(dir) && members(*i))
            .map(|(_, u)| (u.info.name.to_string(), u.ir_hash.clone()))
            .collect(),
    };
    let drop_overlay = || -> Result<(), String> {
        for dir in &pkg_dirs {
            remove_if_exists(&dir.join(OVERLAY_INDEX))?;
        }
        remove_if_exists(&overlay)?;
        remove_if_exists(&overlay_trace_path)
    };
    // The base kept: what it holds that is current, recorded with its module as it is now
    // ([`up_to_date`] compares that).
    let keep_base = || -> Result<(), String> {
        let mut kept = base.clone().unwrap_or_default();
        for (o, now) in &objects {
            if same_object(kept.get(o), now) {
                kept.insert(o.clone(), now.clone());
            }
        }
        write_changed(
            &base_trace_path,
            &link_trace_contents(&compiler, kept.iter()),
        )
    };
    let (linked, linked_lib) = match &link {
        Link::Full => {
            let objs: Vec<PathBuf> = units.iter().map(|u| u.obj.clone()).collect();
            aot::link_shared(&objs, &lib)?;
            let entries: HashMap<PathBuf, LinkEntry> = objects.iter().cloned().collect();
            write_changed(
                &base_trace_path,
                &link_trace_contents(&compiler, entries.iter()),
            )?;
            if cancelled() {
                return Err(SUPERSEDED.to_string());
            }
            // Per package directory, what loading reads: the library, its compiler, and the IR
            // hash each of the directory's modules was compiled from.
            let manifest = aot::Manifest {
                lib: lib.clone(),
                modules: units
                    .iter()
                    .map(|u| (u.info.name.to_string(), u.ir.clone(), u.ir_hash.clone()))
                    .collect(),
            };
            for dir in &pkg_dirs {
                std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
                manifest.write(&dir.join("manifest.toml"))?;
                index_of(dir, &|_| true, &lib).write(&dir.join(aot::LIBRARY_FILE))?;
            }
            drop_overlay()?;
            (true, lib.clone())
        }
        Link::BaseOnly => {
            drop_overlay()?;
            keep_base()?;
            (false, lib.clone())
        }
        Link::Overlay(changed) => {
            let entries: HashMap<PathBuf, LinkEntry> =
                changed.iter().map(|&i| objects[i].clone()).collect();
            let current = overlay.is_file()
                && read_link_trace(&overlay_trace_path, &compiler)
                    .is_some_and(|had| same_objects(&had, &entries));
            if !current {
                let mut objs: Vec<PathBuf> =
                    changed.iter().map(|&i| units[i].obj.clone()).collect();
                // Linked against the base: the overlay needs the base's symbols, and as its
                // dependency the base loads after it, so the overlay's definitions interpose.
                objs.push(lib.clone());
                aot::link_shared(&objs, &overlay)?;
            }
            write_changed(
                &overlay_trace_path,
                &link_trace_contents(&compiler, entries.iter()),
            )?;
            keep_base()?;
            if cancelled() {
                return Err(SUPERSEDED.to_string());
            }
            let in_overlay: HashSet<usize> = changed.iter().copied().collect();
            for dir in &pkg_dirs {
                let index = index_of(dir, &|i| in_overlay.contains(&i), &overlay);
                let path = dir.join(OVERLAY_INDEX);
                if index.members.is_empty() {
                    remove_if_exists(&path)?;
                } else {
                    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
                    index.write(&path)?;
                }
            }
            (!current, overlay.clone())
        }
    };
    Ok(AotReport {
        modules: units.len(),
        compiled: stale.len(),
        lib: linked_lib,
        linked,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_round_trip_exactly() {
        // `_private.A.0.f`: a numeric component must stay numeric.
        let n = Name::from_dotted("_private.A").num(0).str("f");
        let v = name_json(&n);
        assert_eq!(v, json!(["_private", "A", 0, "f"]));
        assert_eq!(name_of_json(&v), Some(n));
        assert_eq!(name_of_json(&json!(["a", true])), None);
    }

    /// spec 015 FR7: an object's trace gives back what its compilation asked, whatever the question,
    /// for the module, IR and compiler it was made of and no other.
    #[test]
    fn traces_match_only_their_inputs() {
        let n = Name::from_dotted("Lean.Expr.app");
        let reads = Reads {
            questions: QUESTIONS.into_iter().map(|q| (n.clone(), q)).collect(),
            answers: 0xff,
        };
        let t = trace_json("ir1", "m1", "c1", &reads);
        assert_eq!(trace_reads(&t, "ir1", "m1", "c1"), Some(reads));
        assert_eq!(trace_reads(&t, "ir2", "m1", "c1"), None);
        assert_eq!(trace_reads(&t, "ir1", "m2", "c1"), None);
        assert_eq!(trace_reads(&t, "ir1", "m1", "c2"), None);
        let part = json!({"ir": "ir1", "module": "m1", "compiler": "c1"});
        assert_eq!(trace_reads(&part, "ir1", "m1", "c1"), None);
    }

    /// spec 015 FR7: a newer build's generation supersedes an older background update, and
    /// updates take the library lock one at a time.
    #[test]
    fn newer_generations_supersede_older_updates() {
        let dir = std::env::temp_dir().join(format!("slean-aot-gen-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(read_generation(&dir), 0);
        let g1 = next_generation(&dir).unwrap();
        let g2 = next_generation(&dir).unwrap();
        assert_eq!((g1, g2), (1, 2));
        assert!(read_generation(&dir) > g1);
        assert!(read_generation(&dir) <= g2);
        let held = lock(&dir).unwrap();
        let other = std::fs::OpenOptions::new()
            .write(true)
            .open(dir.join("aot.lock"))
            .unwrap();
        assert!(other.try_lock().is_err());
        drop(held);
        assert!(other.try_lock().is_ok());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 015 FR37: slean's `lake` starts an update for a workspace with a dependency when none
    /// is running, at the current generation (it supersedes nothing), and none for a workspace
    /// without dependencies or while an update holds the lock.
    #[test]
    fn lake_starts_an_update_for_dependencies_when_none_runs() {
        let dir = std::env::temp_dir().join(format!("slean-aot-auto-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let manifest = |deps: &str| {
            let m = format!(r#"{{"version": "1.1.0", "name": "root", "packages": [{deps}]}}"#);
            std::fs::write(dir.join("lake-manifest.json"), m).unwrap();
        };
        manifest("");
        assert_eq!(auto_update_plan(&dir), None, "no dependency");
        manifest(r#"{"type": "git", "name": "dep", "rev": "0", "url": "u"}"#);
        let root = dir.canonicalize().unwrap().join(".lake/build/slean");
        assert_eq!(auto_update_plan(&dir), Some((root.clone(), 0)));
        next_generation(&root).unwrap();
        assert_eq!(
            auto_update_plan(&dir),
            Some((root.clone(), 1)),
            "the current one"
        );
        let held = lock(&root).unwrap();
        assert_eq!(auto_update_plan(&dir), None, "an update runs");
        drop(held);
        assert_eq!(auto_update_plan(&dir), Some((root, 1)));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 015 FR7: an edit goes to the overlay and leaves the base; a missing base or too many
    /// changes relink the base in full.
    #[test]
    fn edits_go_to_the_overlay_and_the_base_stays() {
        let entry = |i: usize, h: &str| {
            (
                PathBuf::from(format!("M{i}.o")),
                (
                    PathBuf::from(format!("M{i}.ir")),
                    h.to_string(),
                    format!("d{h}"),
                ),
            )
        };
        let objects: Vec<(PathBuf, LinkEntry)> = (0..100).map(|i| entry(i, "a")).collect();
        let base: HashMap<PathBuf, LinkEntry> = objects.iter().cloned().collect();
        assert_eq!(plan_link(None, &objects), Link::Full);
        assert_eq!(plan_link(Some(&base), &objects), Link::BaseOnly);
        let mut edited = objects.clone();
        edited[7] = entry(7, "b");
        edited.push(entry(100, "a"));
        assert_eq!(plan_link(Some(&base), &edited), Link::Overlay(vec![7, 100]));
        let many: Vec<(PathBuf, LinkEntry)> = (0..100).map(|i| entry(i, "c")).collect();
        assert_eq!(plan_link(Some(&base), &many), Link::Full);
        let trace = link_trace_contents("c1", base.iter());
        let dir = std::env::temp_dir().join(format!("slean-aot-trace-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("lib.trace");
        std::fs::write(&path, &trace).unwrap();
        assert_eq!(read_link_trace(&path, "c1"), Some(base.clone()));
        assert_eq!(read_link_trace(&path, "c2"), None);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
