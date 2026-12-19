//! `slean build --aot`: native code for the workspace's packages, compiled ahead of time by
//! slean-ir (Cranelift) and linked into one shared library that slean loads while it is up to
//! date.
//!
//! Each module's object is `<pkg>/.lake/build/slean/<Module>.o`, next to its trace
//! `<Module>.o.trace`: the module's IR hash (Lake's `.ir.hash`), the compiler, and a hash of the
//! signature of every declaration of another module the object refers to. An unchanged trace
//! skips the compilation (early cutoff, as for oleans). The library
//! `<root>/.lake/build/slean/lib<root>.slean.so` holds every object (and the Lake modules
//! packages import, which `lean` does not link); its `manifest.toml` lists each module's IR
//! hash and is written next to every participating package's library, so slean finds it from
//! any of their library directories and loads it only while every hash is current. Lake's own
//! directories are never written.

use rayon::prelude::*;
use serde_json::{Value, json};
use slean_ir::fileenv::{FileEnv, ModuleInfo};
use slean_ir::jit::JitEnv;
use slean_ir::jit::aot;
use slean_ir::name::{Comp, Name};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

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
            let mut found: HashMap<String, PathBuf> = HashMap::new();
            let mut stack = vec![lib_dir.clone()];
            while let Some(d) = stack.pop() {
                let Ok(rd) = std::fs::read_dir(&d) else {
                    continue;
                };
                for e in rd.flatten() {
                    let path = e.path();
                    if path.is_dir() {
                        stack.push(path);
                        continue;
                    }
                    let Ok(rel) = path.strip_prefix(&lib_dir) else {
                        continue;
                    };
                    let rel = rel.to_string_lossy().replace('\\', "/");
                    // A module's `.ir` wins over its `.olean` (the module system's IR file).
                    if let Some(stem) = rel.strip_suffix(".ir") {
                        found.insert(stem.to_string(), path.clone());
                    } else if let Some(stem) = rel.strip_suffix(".olean") {
                        found.entry(stem.to_string()).or_insert(path.clone());
                    }
                }
            }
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

/// A module to compile: its IR file, its object and the object's trace.
struct Unit {
    info: Arc<ModuleInfo>,
    ir: PathBuf,
    obj: PathBuf,
    trace: PathBuf,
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

/// The reads recorded in a trace whose IR hash and compiler are `ir_hash` and `compiler`; `None`
/// if the trace is for other inputs or unreadable.
fn trace_reads(trace: &Value, ir_hash: &str, compiler: &str) -> Option<Vec<(Name, String)>> {
    if trace.get("ir")?.as_str()? != ir_hash || trace.get("compiler")?.as_str()? != compiler {
        return None;
    }
    trace
        .get("reads")?
        .as_array()?
        .iter()
        .map(|r| {
            let r = r.as_array()?;
            Some((name_of_json(r.first()?)?, r.get(1)?.as_str()?.to_string()))
        })
        .collect()
}

/// At startup: notes the package library directories of `LEAN_PATH` that have an ahead-of-time
/// library ([`aot::register`]: one `stat` each). A library is loaded only once modules of it are
/// imported and all of those are current ([`note_import`], [`aot::ensure_loaded`]), so every
/// result is the interpreter's (spec 015 FR1); `SLEAN_LOG=aot` says what was decided.
pub fn load_from_env() {
    let Some(lp) = std::env::var_os("LEAN_PATH") else {
        return;
    };
    let dirs: Vec<PathBuf> = std::env::split_paths(&lp).collect();
    aot::register(&dirs);
}

/// The import hook: called with each imported module's `.olean` path as it is read.
pub fn note_import(olean: &Path) {
    aot::note_import(olean);
}

/// spec 015 FR4: the packages' native code as a process that runs Lean code takes it: the package
/// library directories of `LEAN_PATH` noted ([`load_from_env`]), and each imported module noted as
/// it is read ([`note_import`]). A fork server's zygote and Lake's worker do it before they fork
/// their runs, which inherit it.
pub fn set_up() {
    load_from_env();
    slean_olean_abi::externs::set_olean_read_hook(note_import);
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

/// What a link trace records of an object: its IR file, the IR hash it was compiled from and
/// the digest of its trace (which also covers the signatures it read).
type LinkEntry = (PathBuf, String, String);

/// A link trace: the compiler, then one line `<object>\t<IR file>\t<IR hash>\t<trace digest>`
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
/// object with its current entry.
fn plan_link(base: Option<&HashMap<PathBuf, LinkEntry>>, objects: &[(PathBuf, LinkEntry)]) -> Link {
    let Some(base) = base else {
        return Link::Full;
    };
    let changed: Vec<usize> = (0..objects.len())
        .filter(|&i| base.get(&objects[i].0) != Some(&objects[i].1))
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
/// member, Lake's) has the IR hash its object in the overlay, else the base, was compiled from.
/// Then every signature an object read is unchanged too, since signatures come from the IR.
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
        if recorded_ir != *ir || aot::ir_hash(ir).ok()? != h || !obj.is_file() {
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
        if aot::ir_hash(&ir).ok()? != h || !obj.is_file() {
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
/// are its log's. `lean` itself never writes a library.
pub fn auto_update(dir: &Path) {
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
pub fn update(plan: &AotWorkspace, jobs: usize, generation: u64) -> Result<AotReport, String> {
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
    build_with(plan, jobs, &superseded)
}

/// Compiles the package modules of `plan` that are out of date and links the library, in the
/// foreground (`slean build --aot`): after any background update, and stopping it.
pub fn build(plan: &AotWorkspace, jobs: usize) -> Result<AotReport, String> {
    let root = root_dir(plan);
    next_generation(&root)?;
    let _lock = lock(&root)?;
    build_with(plan, jobs, &|| false)
}

/// [`build`] with a cancellation check, consulted before each object, the link and the
/// manifests (nothing is replaced once it says so).
fn build_with(
    plan: &AotWorkspace,
    jobs: usize,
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
    let env = Arc::new(FileEnv::open_modules(&roots, &search)?);
    let jit_env: Arc<dyn JitEnv> = env.clone();
    let lake = Name::from_dotted("Lake");
    let mut units = Vec::new();
    let mut pkg_dirs: Vec<PathBuf> = vec![root_dir.clone()];
    for info in env.module_infos()? {
        let (ir, dir) = if let Some((i, ir)) = by_name.get(&info.name) {
            let m = &plan.modules[*i];
            let dir = plan.packages[m.pkg].build_dir.join("slean");
            if !pkg_dirs.contains(&dir) {
                pkg_dirs.push(dir.clone());
            }
            (ir.clone(), dir)
        } else if info.package.is_none() && lake.is_prefix_of(&info.name) {
            // Lake's modules that packages import: `lean` does not link Lake's library.
            (
                core_lib.join(module_path(&info.name, "ir")),
                root_dir.join("core"),
            )
        } else {
            continue;
        };
        let file = info.name.to_string();
        units.push(Unit {
            obj: dir.join(format!("{file}.o")),
            trace: dir.join(format!("{file}.o.trace")),
            ir,
            info: Arc::new(info),
        });
    }
    let ir_hashes: Vec<String> = units
        .iter()
        .map(|u| aot::ir_hash(&u.ir))
        .collect::<Result<_, _>>()?;
    // Up to date: the object exists and its trace has the same IR hash, compiler, and read
    // signatures.
    let recorded: Vec<Option<Vec<(Name, String)>>> = units
        .iter()
        .zip(&ir_hashes)
        .map(|(u, h)| {
            if !u.obj.is_file() {
                return None;
            }
            let t: Value = serde_json::from_str(&std::fs::read_to_string(&u.trace).ok()?).ok()?;
            trace_reads(&t, h, &compiler)
        })
        .collect();
    let needed: HashSet<&Name> = recorded
        .iter()
        .flatten()
        .flat_map(|r| r.iter().map(|(n, _)| n))
        .collect();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs.max(1))
        .build()
        .map_err(|e| e.to_string())?;
    let current: HashMap<&Name, Option<String>> = pool.install(|| {
        needed
            .into_par_iter()
            .map(|n| {
                let h = aot::signature_hash(&*jit_env, n).map(|h| format!("{h:016x}"));
                (n, h)
            })
            .collect()
    });
    let stale: Vec<usize> = (0..units.len())
        .filter(|&i| match &recorded[i] {
            Some(reads) => reads
                .iter()
                .any(|(n, h)| current.get(n).and_then(|c| c.as_deref()) != Some(h.as_str())),
            None => true,
        })
        .collect();
    let errors = Mutex::new(Vec::new());
    pool.install(|| {
        stale.par_iter().for_each(|&i| {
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
                let trace = json!({
                    "ir": ir_hashes[i],
                    "compiler": compiler,
                    "version": aot::VERSION,
                    "reads": stats.reads.iter()
                        .map(|(n, h)| json!([name_json(n), format!("{h:016x}")]))
                        .collect::<Vec<_>>(),
                });
                std::fs::write(&u.trace, trace.to_string())
                    .map_err(|e| format!("{}: {e}", u.trace.display()))
            })();
            if let Err(e) = r {
                errors.lock().unwrap().push(format!("{}: {e}", u.info.name));
            }
        })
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
        .zip(&ir_hashes)
        .map(|(u, h)| {
            (
                u.obj.clone(),
                (u.ir.clone(), h.clone(), trace_digest(&u.trace)),
            )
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
            .zip(&ir_hashes)
            .enumerate()
            .filter(|(i, (u, _))| u.obj.parent() == Some(dir) && members(*i))
            .map(|(_, (u, h))| (u.info.name.to_string(), h.clone()))
            .collect(),
    };
    let drop_overlay = || -> Result<(), String> {
        for dir in &pkg_dirs {
            remove_if_exists(&dir.join(OVERLAY_INDEX))?;
        }
        remove_if_exists(&overlay)?;
        remove_if_exists(&overlay_trace_path)
    };
    let (linked, linked_lib) = match &link {
        Link::Full => {
            let objs: Vec<PathBuf> = units.iter().map(|u| u.obj.clone()).collect();
            aot::link_shared(&objs, &lib)?;
            let entries: HashMap<PathBuf, LinkEntry> = objects.iter().cloned().collect();
            std::fs::write(
                &base_trace_path,
                link_trace_contents(&compiler, entries.iter()),
            )
            .map_err(|e| format!("{}: {e}", base_trace_path.display()))?;
            if cancelled() {
                return Err(SUPERSEDED.to_string());
            }
            // Per package directory, what loading reads: the library, its compiler, and the IR
            // hash each of the directory's modules was compiled from.
            let manifest = aot::Manifest {
                lib: lib.clone(),
                modules: units
                    .iter()
                    .zip(&ir_hashes)
                    .map(|(u, h)| (u.info.name.to_string(), u.ir.clone(), h.clone()))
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
            (false, lib.clone())
        }
        Link::Overlay(changed) => {
            let entries: HashMap<PathBuf, LinkEntry> =
                changed.iter().map(|&i| objects[i].clone()).collect();
            let contents = link_trace_contents(&compiler, entries.iter());
            let current = overlay.is_file()
                && std::fs::read_to_string(&overlay_trace_path).ok().as_deref()
                    == Some(contents.as_str());
            if !current {
                let mut objs: Vec<PathBuf> =
                    changed.iter().map(|&i| units[i].obj.clone()).collect();
                // Linked against the base: the overlay needs the base's symbols, and as its
                // dependency the base loads after it, so the overlay's definitions interpose.
                objs.push(lib.clone());
                aot::link_shared(&objs, &overlay)?;
                std::fs::write(&overlay_trace_path, &contents)
                    .map_err(|e| format!("{}: {e}", overlay_trace_path.display()))?;
            }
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

    #[test]
    fn traces_match_only_their_inputs() {
        let n = Name::from_dotted("Lean.Expr.app");
        let t = json!({"ir": "h1", "compiler": "c1", "reads": [[name_json(&n), "00ff"]]});
        assert_eq!(
            trace_reads(&t, "h1", "c1"),
            Some(vec![(n, "00ff".to_string())])
        );
        assert_eq!(trace_reads(&t, "h2", "c1"), None);
        assert_eq!(trace_reads(&t, "h1", "c2"), None);
        assert_eq!(trace_reads(&json!({"ir": "h1"}), "h1", "c1"), None);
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
