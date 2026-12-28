//! Fetching and preparing packages, and building one side (spec 040 FR65).

use super::compare::{self, NormalizedLog, Stamp};
use super::local::Local;
use super::manifest::Package;
use super::programs::{self, Declared, ProgramRun};
use serde::{Deserialize, Serialize};
use slean_oracle::process::{self, Exit, Spec, Usage};
use slean_oracle::toolchain::{self, Reference};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Bumped when what a prepared tree holds changes.
pub const PREPARE_VERSION: u64 = 2;

/// Copies `src` to `dest` (which must not exist): a symbolic link as one, a file or a directory with all that's in it with its mode and the time of its last
/// change. Copy-on-write where the file system can, as `std::fs::copy` is: btrfs, XFS and macOS' APFS share the blocks until either side writes.
pub fn cow_copy(src: &Path, dest: &Path) -> Result<(), String> {
    if let Some(p) = dest.parent() {
        std::fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    copy_as_it_is(src, dest)
}

fn copy_as_it_is(src: &Path, dest: &Path) -> Result<(), String> {
    let of = |p: &Path| {
        let p = p.display().to_string();
        move |e: std::io::Error| format!("{p}: {e}")
    };
    let is = src.symlink_metadata().map_err(of(src))?;
    if is.is_symlink() {
        let to = std::fs::read_link(src).map_err(of(src))?;
        return slean_oracle::fetch::symlink_any(&to, dest).map_err(of(dest));
    }
    if is.is_dir() {
        std::fs::create_dir(dest).map_err(of(dest))?;
        for e in std::fs::read_dir(src).map_err(of(src))? {
            let name = e.map_err(of(src))?.file_name();
            copy_as_it_is(&src.join(&name), &dest.join(&name))?;
        }
        std::fs::set_permissions(dest, is.permissions()).map_err(of(dest))?;
    } else {
        std::fs::copy(src, dest).map_err(of(src))?;
    }
    let changed = is.modified().map_err(of(src))?;
    let copy = std::fs::File::open(dest).map_err(of(dest))?;
    copy.set_modified(changed).map_err(of(dest))
}

pub fn remove(p: &Path) -> Result<(), String> {
    slean_oracle::fetch::remove_tree(p)
}

/// A package's work directory, resolved through symbolic links (FR2): where its builds' outputs
/// say their sources are.
pub fn resolved_work(cache: &Path, key: &str) -> Option<String> {
    let c = cache.canonicalize().ok()?;
    Some(c.join("work").join(key).to_string_lossy().to_string())
}

/// Whether a cached reference result serves this run: one without instruction counts does not
/// serve a run that counts them (FR19), and a byte comparison takes one only from a build at the
/// same resolved work path (FR2; out of the box, Lean's results are compared with paths masked).
pub fn reference_reusable(
    cached: &SideRun,
    out_of_the_box: bool,
    instructions: bool,
    resolved: Option<&str>,
) -> bool {
    (!instructions || cached.usage.instructions.is_some())
        && (out_of_the_box || (resolved.is_some() && cached.work_resolved.as_deref() == resolved))
}

/// FR21: reads every regular file under `dir` once and returns the bytes read, so that a fresh
/// copy's files (new inodes, whose page cache starts cold even when their blocks are shared with
/// the original) are in the page cache before a timed build: each side's toolchain copy is warmed
/// this way, untimed, so neither side's timing includes reading its toolchain off disk.
pub fn warm_page_cache(dir: &Path) -> Result<u64, String> {
    use std::io::Read;
    let mut total = 0u64;
    let mut buf = vec![0u8; 1 << 20];
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let entries = std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("{}: {e}", d.display()))?;
            let ty = entry.file_type().map_err(|e| e.to_string())?;
            let path = entry.path();
            if ty.is_dir() {
                stack.push(path);
            } else if ty.is_file() {
                let mut f =
                    std::fs::File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                loop {
                    let n = f
                        .read(&mut buf)
                        .map_err(|e| format!("{}: {e}", path.display()))?;
                    if n == 0 {
                        break;
                    }
                    total += n as u64;
                }
            }
        }
    }
    Ok(total)
}

/// The lock of one source checkout (`name@commit`), shared by every fetch of it in this process.
fn source_lock(key: &str) -> std::sync::Arc<std::sync::Mutex<()>> {
    type Locks = std::sync::Mutex<BTreeMap<String, std::sync::Arc<std::sync::Mutex<()>>>>;
    static LOCKS: std::sync::LazyLock<Locks> = std::sync::LazyLock::new(Default::default);
    let mut locks = LOCKS.lock().unwrap_or_else(|e| e.into_inner());
    locks.entry(key.to_string()).or_default().clone()
}

/// The checkout of `pkg` at its commit under `<cache>/src` (fetched alone, without history;
/// submodules too), made once. FR113: from this machine's repositories, if `local` has some: without its submodules then.
pub fn fetch(
    pkg: &Package,
    cache: &Path,
    logs: &Path,
    local: Option<&Local>,
) -> Result<PathBuf, String> {
    let key = format!(
        "{}@{}",
        super::manifest::sanitize(&pkg.name),
        &pkg.rev[..12]
    );
    let dest = cache.join("src").join(&key);
    let marker = cache.join("src").join(format!("{key}.rev"));
    // Packages of one repository at one commit (its subdirectories) share this checkout: a
    // concurrent fetch of it waits for the first and then finds it made.
    let lock = source_lock(&key);
    let _guard = lock.lock().unwrap_or_else(|e| e.into_inner());
    if dest.is_dir() && std::fs::read_to_string(&marker).is_ok_and(|s| s.trim() == pkg.rev) {
        return Ok(dest);
    }
    let tmp = cache.join("src").join(format!("{key}.tmp"));
    remove(&tmp)?;
    remove(&dest)?;
    let put = || {
        std::fs::rename(&tmp, &dest).map_err(|e| format!("{}: {e}", dest.display()))?;
        std::fs::write(&marker, &pkg.rev).map_err(|e| e.to_string())
    };
    if let Some(local) = local {
        local.checkout(&pkg.url, &pkg.rev, &tmp)?;
        return put().map(|()| dest.clone());
    }
    std::fs::create_dir_all(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    std::fs::create_dir_all(logs).map_err(|e| e.to_string())?;
    let log = logs.join("fetch.log");
    let git = |args: &[&str]| {
        process::run_checked(
            &Spec::new("git", &tmp)
                .args(args)
                .timeout(Duration::from_secs(1800)),
            &log,
            &format!("git {}", args.join(" ")),
        )
    };
    git(&["init", "--quiet"])?;
    git(&["remote", "add", "origin", &pkg.url])?;
    git(&["fetch", "--quiet", "--depth", "1", "origin", &pkg.rev]).map_err(|e| {
        // (a machine without a network needs another's)
        let (src, mathlib) = (cache.join("src"), cache.join("mathlib-cache"));
        format!(
            "{e}\nWithout a network, {} and {} have to be there already, from a machine that has them.",
            src.display(),
            mathlib.display()
        )
    })?;
    git(&["checkout", "--quiet", "--detach", "FETCH_HEAD"])?;
    if tmp.join(".gitmodules").is_file() {
        git(&[
            "submodule",
            "update",
            "--quiet",
            "--init",
            "--recursive",
            "--depth",
            "1",
        ])?;
    }
    put().map(|()| dest.clone())
}

/// A package ready to build: its prepared tree and what it holds.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Prepared {
    pub base: PathBuf,
    /// The workspace inside it (the subdirectory, when the package names one).
    pub workspace_rel: String,
    /// The dependencies Lake resolved (`name rev`), from the workspace's manifest.
    pub dependencies: Vec<String>,
    /// Whether Mathlib's cache was fetched.
    pub mathlib_cache: bool,
    /// Files of slice modules removed.
    pub removed: usize,
    /// The workspace's own `lean-toolchain` (both sides build with the branch's release whatever
    /// it says).
    #[serde(default)]
    pub lean_toolchain: String,
    /// The Mathlib revision the workspace pinned when it was moved to the release's Mathlib
    /// (FR84).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mathlib_retargeted_from: Option<String>,
    /// FR123: what the package declares, where everything is asked for.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub declared: Option<Declared>,
}

/// The dependencies a workspace's `lake-manifest.json` lists (`name rev`).
pub fn manifest_dependencies(ws: &Path) -> Vec<String> {
    let Ok(text) = std::fs::read_to_string(ws.join("lake-manifest.json")) else {
        return vec![];
    };
    let v: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
    v["packages"]
        .as_array()
        .map(|a| {
            a.iter()
                .map(|p| {
                    format!(
                        "{} {}",
                        p["name"].as_str().unwrap_or("?"),
                        p["rev"].as_str().unwrap_or("-")
                    )
                })
                .collect()
        })
        .unwrap_or_default()
}

/// Whether a workspace is Mathlib or depends on it (its manifest's name or packages).
pub fn needs_mathlib_cache(ws: &Path) -> bool {
    let Ok(text) = std::fs::read_to_string(ws.join("lake-manifest.json")) else {
        return false;
    };
    let v: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
    v["name"].as_str() == Some("mathlib")
        || v["packages"]
            .as_array()
            .is_some_and(|a| a.iter().any(|p| p["name"].as_str() == Some("mathlib")))
}

/// Mathlib's commit for the branch's Lean, the revision whose cache its builds can use.
pub use slean_base::lean_release::MATHLIB as MATHLIB_REV;

/// The Mathlib revision a workspace's `lake-manifest.json` pins, if it depends on Mathlib.
pub fn mathlib_pin(ws: &Path) -> Option<String> {
    let text = std::fs::read_to_string(ws.join("lake-manifest.json")).ok()?;
    let v: serde_json::Value = serde_json::from_str(&text).ok()?;
    v["packages"]
        .as_array()?
        .iter()
        .find(|p| p["name"].as_str() == Some("mathlib"))
        .and_then(|p| p["rev"].as_str())
        .map(str::to_string)
}

/// Moves a workspace to Mathlib's commit `rev` (FR84, the release's): every entry of its `lake-manifest.json` that
/// that Mathlib's manifest (`reference`) also lists, Mathlib's own included, takes that
/// manifest's revision, and the dependencies it lists that the workspace's lacks are added as
/// inherited entries. The workspace's own sources are untouched.
pub fn retarget_mathlib(ws: &Path, rev: &str, reference: &Path) -> Result<(), String> {
    let path = ws.join("lake-manifest.json");
    let read = |p: &Path| -> Result<serde_json::Value, String> {
        let t = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        serde_json::from_str(&t).map_err(|e| format!("{}: {e}", p.display()))
    };
    let mut m = read(&path)?;
    let r = read(reference)?;
    let theirs: Vec<serde_json::Value> = r["packages"].as_array().cloned().unwrap_or_default();
    let pkgs = m["packages"]
        .as_array_mut()
        .ok_or("lake-manifest.json: no packages")?;
    for p in pkgs.iter_mut() {
        let name = p["name"].as_str().unwrap_or("").to_string();
        if name == "mathlib" {
            p["rev"] = serde_json::Value::String(rev.into());
        } else if let Some(t) = theirs.iter().find(|t| t["name"].as_str() == Some(&name)) {
            p["rev"] = t["rev"].clone();
        }
    }
    for t in &theirs {
        if !pkgs.iter().any(|p| p["name"] == t["name"]) {
            let mut e = t.clone();
            e["inherited"] = serde_json::Value::Bool(true);
            pkgs.push(e);
        }
    }
    let text = serde_json::to_string_pretty(&m).map_err(|e| e.to_string())?;
    std::fs::write(&path, text + "\n").map_err(|e| format!("{}: {e}", path.display()))
}

/// Removes Lake's compiled configurations (what's in a `.lake/config`) of the workspace and its packages, so that each side
/// elaborates them itself, and says what they warn of. Returns how many files.
pub fn remove_compiled_configs(tree: &Path) -> Result<usize, String> {
    let mut n = 0;
    for (rel, _) in compare::listing(tree)? {
        if format!("/{rel}").contains("/.lake/config/") {
            std::fs::remove_file(tree.join(&rel)).map_err(|e| format!("{rel}: {e}"))?;
            n += 1;
        }
    }
    Ok(n)
}

/// Removes the built outputs of `module` (every `<path>.*` under `lib/lean` and `ir` of each
/// build directory of the workspace and its packages). Returns how many files.
pub fn remove_module_outputs(ws: &Path, module: &str) -> Result<usize, String> {
    let rel = module.replace('.', "/");
    let (dir_rel, stem) = match rel.rsplit_once('/') {
        Some((d, s)) => (d.to_string(), s.to_string()),
        None => (String::new(), rel.clone()),
    };
    let mut builds = vec![ws.join(".lake").join("build")];
    if let Ok(rd) = std::fs::read_dir(ws.join(".lake").join("packages")) {
        for e in rd.flatten() {
            builds.push(e.path().join(".lake").join("build"));
        }
    }
    let prefix = format!("{stem}.");
    let mut n = 0;
    for b in builds {
        for sub in ["lib/lean", "ir"] {
            let dir = b.join(sub).join(&dir_rel);
            let Ok(rd) = std::fs::read_dir(&dir) else {
                continue;
            };
            for e in rd.flatten() {
                let name = e.file_name().to_string_lossy().to_string();
                if name.starts_with(&prefix) && e.path().is_file() {
                    std::fs::remove_file(e.path()).map_err(|e| e.to_string())?;
                    n += 1;
                }
            }
        }
    }
    Ok(n)
}

/// The environment of a build on either side (FR2): the oracle's clean environment, the side's
/// toolchain first on `PATH`, `jobs` worker threads, a fresh cache home, the package's own
/// variables, and `own` (slean's switches) padded to the same count on both sides.
#[allow(clippy::too_many_arguments)]
pub fn build_spec(
    program: &Path,
    args: &[String],
    cwd: &Path,
    toolchain_bin: &Path,
    jobs: usize,
    cache_home: &Path,
    pkg_env: &[(String, String)],
    own: &[(String, String)],
    cpus: Option<&str>,
    timeout: Duration,
) -> Spec {
    let mut spec = match cpus {
        Some(c) => Spec::new("taskset", cwd)
            .args(["-c", c])
            .arg(program)
            .args(args),
        None => Spec::new(program, cwd).args(args),
    };
    spec = toolchain::clean_env(spec);
    let mut path = std::ffi::OsString::from(toolchain_bin);
    if let Some(p) = std::env::var_os("PATH") {
        path.push(":");
        path.push(p);
    }
    spec = spec
        .env("PATH", path)
        .env("LEAN_NUM_THREADS", jobs.to_string())
        .env("XDG_CACHE_HOME", cache_home)
        .timeout(timeout);
    for (k, v) in pkg_env {
        spec = spec.env(k, v);
    }
    for (k, v) in own {
        spec = spec.env(k, v);
    }
    for i in own.len()..own.len() + slean_oracle::slean::padding_slots(own.len()) {
        spec = spec.env(format!("SLEAN_PAD_{i}"), "0");
    }
    spec
}

/// Prepares `pkg` once (FR2) with the reference's Lake: a copy of the checkout, dependencies
/// resolved (`lake env true`), Mathlib's cache fetched when Mathlib is a dependency, the slice's
/// module outputs removed, and Lake's compiled configurations removed. FR113: with `local`, all of it from this machine.
/// FR123: with `everything`, what the package declares is read too.
pub fn prepare(
    pkg: &Package,
    cache: &Path,
    reference: &Reference,
    logs: &Path,
    local: Option<&Local>,
    everything: bool,
) -> Result<Prepared, String> {
    let src = fetch(pkg, cache, logs, local)?;
    let key = pkg.key();
    // A workspace on another Mathlib is moved to the release's Mathlib (FR84): its cache matches
    // the toolchain both sides build with, where another revision's would rebuild Mathlib. A run
    // with another reference version (FR80) keeps the workspace's own Mathlib.
    let toolchain = reference.name();
    // (FR113: on a Mathlib that is built here, whatever the version)
    let built = local.and_then(Local::mathlib);
    let mathlib_rev = built.map_or(MATHLIB_REV, |(_, commit)| commit);
    let moves = built.is_some() || toolchain == super::manifest::TOOLCHAIN;
    let retarget = mathlib_pin(&src.join(pkg.subdir.as_deref().unwrap_or("")))
        .filter(|r| r != mathlib_rev && moves);
    let base = cache.join("base").join(&key);
    let marker = cache.join("base").join(format!("{key}.prepared.json"));
    let mut k = slean_oracle::hash::KeyBuilder::new("corpus-prepare");
    k.u64(PREPARE_VERSION)
        .str(&reference.githash)
        .str(&pkg.url)
        .str(&pkg.rev)
        .str(pkg.subdir.as_deref().unwrap_or(""))
        .str(&pkg.rebuild.join("\n"))
        .str(&pkg.env.join("\n"))
        .str(if pkg.from_source { "from-source" } else { "" });
    if let Some(r) = &retarget {
        k.str("retarget-mathlib").str(r).str(mathlib_rev);
    }
    if let Some((ws, _)) = built {
        k.str("built-mathlib").str(&ws.to_string_lossy());
    }
    if everything {
        k.str("everything");
    }
    let want = k.finish().hex();
    if base.is_dir()
        && let Ok(text) = std::fs::read_to_string(&marker)
        && let Ok((have, p)) = serde_json::from_str::<(String, Prepared)>(&text)
        && have == want
    {
        return Ok(p);
    }
    remove(&marker)?;
    remove(&base)?;
    cow_copy(&src, &base)?;
    let workspace_rel = pkg.subdir.clone().unwrap_or_default();
    let ws = base.join(&workspace_rel);
    if !ws.join("lakefile.lean").is_file() && !ws.join("lakefile.toml").is_file() {
        return Err(format!(
            "no lakefile.lean or lakefile.toml in {}",
            ws.display()
        ));
    }
    std::fs::create_dir_all(logs).map_err(|e| e.to_string())?;
    if retarget.is_some() {
        let mathlib = Package {
            name: "leanprover-community/mathlib4".into(),
            url: "https://github.com/leanprover-community/mathlib4".into(),
            rev: MATHLIB_REV.into(),
            ..Default::default()
        };
        let theirs = match built {
            Some((ws, _)) => ws.clone(),
            None => fetch(&mathlib, cache, logs, local)?,
        };
        retarget_mathlib(&ws, mathlib_rev, &theirs.join("lake-manifest.json"))?;
    }
    if let Some(local) = local {
        local.lay_packages(&ws)?;
    }
    let env = pkg.env_pairs()?;
    let run = |args: &[&str], log: &str, extra: &[(&str, String)], secs: u64| {
        let mut spec = reference
            .spec("lake", &ws)
            .args(args)
            .timeout(Duration::from_secs(secs));
        for (k, v) in &env {
            spec = spec.env(k, v);
        }
        for (k, v) in extra {
            spec = spec.env(k, v);
        }
        process::run_checked(&spec, &logs.join(log), &format!("lake {}", args.join(" ")))
    };
    run(&["env", "true"], "prepare-deps.log", &[], 3600)?;
    let on_mathlib = needs_mathlib_cache(&ws);
    // A build from the sources only (the `mathlib-source` tier) fetches no Mathlib cache.
    let mathlib_cache = on_mathlib && built.is_none() && !pkg.from_source;
    let lean_toolchain = std::fs::read_to_string(ws.join("lean-toolchain"))
        .map(|s| s.trim().to_string())
        .unwrap_or_default();
    if on_mathlib {
        // Mathlib's cache tool refuses a workspace whose lean-toolchain is not Mathlib's; both
        // sides build with the reference's version whatever the file says, so it says so (FR12,
        // FR20).
        if lean_toolchain != toolchain {
            std::fs::write(ws.join("lean-toolchain"), format!("{toolchain}\n"))
                .map_err(|e| e.to_string())?;
        }
    }
    if mathlib_cache {
        let dir = cache.join("mathlib-cache");
        run(
            &["exe", "cache", "get"],
            "prepare-mathlib-cache.log",
            &[("MATHLIB_CACHE_DIR", dir.to_string_lossy().to_string())],
            7200,
        )?;
    }
    let mut removed = 0;
    for m in &pkg.rebuild {
        let n = remove_module_outputs(&ws, m)?;
        if n == 0 {
            return Err(format!(
                "{m}: no built outputs to remove (not a module of the workspace?)"
            ));
        }
        removed += n;
    }
    let mut declared = None;
    if everything {
        let toml = logs.join("declared.toml");
        remove(&toml)?;
        let to = toml.to_string_lossy();
        run(&["translate-config", "toml", &to], "declared.log", &[], 600)?;
        declared = Some(Declared::read(&toml)?);
    }
    remove_compiled_configs(&base)?;
    let p = Prepared {
        base: base.clone(),
        workspace_rel,
        dependencies: manifest_dependencies(&ws),
        mathlib_cache,
        removed,
        lean_toolchain,
        mathlib_retargeted_from: retarget,
        declared,
    };
    std::fs::write(&marker, serde_json::to_string(&(want, &p)).unwrap())
        .map_err(|e| e.to_string())?;
    Ok(p)
}

/// One side's build.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SideRun {
    pub exit: Exit,
    pub usage: Usage,
    pub log: NormalizedLog,
    /// The seconds each target took that the build made, as Lake says (FR104).
    #[serde(default)]
    pub seconds: BTreeMap<String, f64>,
    /// Every file the build created, restamped or deleted, with its content hash.
    pub outputs: BTreeMap<String, String>,
    /// The modules the package packs among the outputs hold (FR94).
    #[serde(default)]
    pub packs: Option<super::modules::Packs>,
    /// The no-op rebuild that followed a successful build (FR9).
    #[serde(default)]
    pub noop: Option<NoopRun>,
    /// spec 031 FR85: Lake's everyday costs besides the no-op, measured after it with
    /// `--lake-probes`.
    #[serde(default)]
    pub probes: Option<LakeProbes>,
    /// FR123: what the package's programs and tests did, where everything was asked for, and FR135: the tests that its manifest's entry names.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub programs: Vec<ProgramRun>,
    /// Where the build's tree was kept, if it was.
    #[serde(default)]
    pub tree: Option<PathBuf>,
    /// Where the build ran, resolved (FR2): outputs that record their source's absolute path
    /// match only a build at the same resolved path, so a byte comparison reuses a cached
    /// reference result only from there.
    #[serde(default)]
    pub work_resolved: Option<String>,
    /// Where its stdout and stderr are.
    pub stdout: PathBuf,
    pub stderr: PathBuf,
    /// Seconds since the epoch when it started.
    pub started_unix: u64,
}

impl SideRun {
    /// What the build gave, as compared.
    pub fn compared(&self) -> compare::Side<'_> {
        compare::Side {
            exit: self.exit,
            log: &self.log,
            outputs: &self.outputs,
            packs: self.packs.as_ref(),
        }
    }
}

/// A no-op rebuild: `lake build` again in the built tree (FR9).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct NoopRun {
    pub exit: Exit,
    pub usage: Usage,
    /// The job count Lake reported.
    pub jobs: Option<u64>,
    /// Files it created, restamped or deleted (a no-op rebuild writes nothing).
    pub changed: Vec<String>,
}

/// spec 031 FR85 (`--lake-probes`): after a successful build and its no-op rebuild, what an
/// editor and an edit cost Lake on the module built last (the root package's newest trace):
/// `lake setup-file` of its source, which an editor runs when it opens the file, and a rebuild
/// after a one-line edit of it (the edit then undone and the module rebuilt, unmeasured, so the
/// kept tree is the build's).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LakeProbes {
    /// The probed source file, relative to the workspace.
    pub file: String,
    pub setup_file: ProbeRun,
    pub edit: ProbeRun,
}

/// One probe's exit and resource usage.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProbeRun {
    pub exit: Exit,
    pub usage: Usage,
}

/// spec 031 FR85: the source the probes of the workspace `ws` measure: `reference`'s (the file the
/// reference side probed) when the workspace has it, so that both sides measure the same module,
/// else [`probe_file`]'s.
pub fn probe_source(ws: &Path, reference: Option<&str>) -> Option<PathBuf> {
    reference
        .map(PathBuf::from)
        .filter(|f| ws.join(f).is_file())
        .or_else(|| probe_file(ws))
}

/// spec 031 FR85: the source of the root package's module built last: the newest `.trace` in the
/// workspace's library directory (`.lake/build/lib/lean`), as Lake writes a module's trace once
/// it is built, mapped back to its `.lean` file: at the same path from the workspace, else the
/// shortest path in the workspace ending with it (a library with its own `srcDir`).
pub fn probe_file(ws: &Path) -> Option<PathBuf> {
    let lib = ws.join(".lake").join("build").join("lib").join("lean");
    let mut newest: Option<(std::time::SystemTime, PathBuf)> = None;
    let mut stack = vec![lib.clone()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let path = e.path();
            let Ok(meta) = e.metadata() else {
                continue;
            };
            if meta.is_dir() {
                stack.push(path);
                continue;
            }
            if path.extension().and_then(|x| x.to_str()) != Some("trace") {
                continue;
            }
            let Ok(m) = meta.modified() else {
                continue;
            };
            if newest.as_ref().is_none_or(|(t, p)| (m, &path) > (*t, p)) {
                newest = Some((m, path));
            }
        }
    }
    let rel = newest?.1.strip_prefix(&lib).ok()?.with_extension("lean");
    if ws.join(&rel).is_file() {
        return Some(rel);
    }
    let mut found: Vec<PathBuf> = Vec::new();
    let mut stack = vec![ws.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let path = e.path();
            let hidden = e.file_name().to_string_lossy().starts_with('.');
            if hidden {
                continue;
            }
            if path.is_dir() {
                stack.push(path);
            } else if path.ends_with(&rel)
                && let Ok(r) = path.strip_prefix(ws)
            {
                found.push(r.to_path_buf());
            }
        }
    }
    found.sort_by_key(|p| (p.components().count(), p.clone()));
    found.into_iter().next()
}

/// FR9: the files a no-op rebuild created, changed or deleted, from the tree's listings before and
/// after it.
fn noop_changes(
    before: &BTreeMap<String, compare::Stamp>,
    after: &BTreeMap<String, compare::Stamp>,
) -> Vec<String> {
    after
        .iter()
        .filter(|(k, v)| before.get(*k) != Some(*v))
        .map(|(k, _)| k.clone())
        .chain(before.keys().filter(|k| !after.contains_key(*k)).cloned())
        .collect()
}

/// What a build needs besides the package.
pub struct BuildSetup<'a> {
    pub cache: &'a Path,
    /// The side's toolchain directory (holding `bin/lake`).
    pub toolchain: &'a Path,
    pub side: &'a str,
    pub jobs: usize,
    pub cpus: Option<&'a str>,
    pub own_env: Vec<(String, String)>,
    pub timeout: Duration,
    /// Where the logs go.
    pub logs: &'a Path,
    pub round: usize,
    /// Count the build's user-space instructions and cycles with `perf stat` (`--instructions`,
    /// FR19): load-independent work, for shared machines.
    pub perf: bool,
    /// Keep one XDG cache home per side across the run's builds, as a user's `~/.cache` (FR18
    /// `--persistent-cache`), instead of a fresh one per build.
    pub persistent_cache: bool,
    /// spec 031 FR85: measure `lake setup-file` and a one-line edit's rebuild after the no-op
    /// (`--lake-probes`).
    pub lake_probes: bool,
    /// spec 031 FR85: the source the reference's probes measured, which slean's then measure too
    /// (the module built last differs between the sides' builds); None for the reference.
    pub probe_file: Option<String>,
}

/// The XDG cache home of a build: one per side kept across builds with `persistent`, else one
/// per build (`run`, the runner's process id), removed before and after it.
pub fn cache_home_for(cache: &Path, run: &str, side: &str, persistent: bool) -> PathBuf {
    let name = if persistent {
        format!("persistent-{side}")
    } else {
        format!("{run}-{side}")
    };
    cache.join("cache-home").join(name)
}

/// The marker in an installed toolchain naming where its own copy is parked, and the marker in a
/// parked copy naming the toolchain it was copied from.
const SLOT_MARKER: &str = ".corpus-slot";
const SOURCE_MARKER: &str = ".corpus-source";

/// Parks the toolchain installed at `<cache>/toolchain/<key>` back in its own slot under
/// `<cache>/toolchain-parked/<key>` (removing one that names no free slot), after its build or
/// before another side's is installed.
fn park_toolchain(cache: &Path, key: &str) -> Result<(), String> {
    let tc = cache.join("toolchain").join(key);
    if !tc.exists() {
        return Ok(());
    }
    let parked_dir = cache.join("toolchain-parked").join(key);
    std::fs::create_dir_all(&parked_dir).map_err(|e| format!("{}: {e}", parked_dir.display()))?;
    let slot = std::fs::read_to_string(tc.join(SLOT_MARKER)).ok();
    match slot.map(|s| parked_dir.join(s.trim())) {
        Some(home) if !home.exists() => std::fs::rename(&tc, &home)
            .map_err(|e| format!("{} -> {}: {e}", tc.display(), home.display())),
        _ => remove(&tc),
    }
}

/// Installs `side`'s toolchain at `<cache>/toolchain/<key>` (DEC-1: the same path on both sides)
/// by renaming that side's own copy in, made once from `source` and parked under
/// `<cache>/toolchain-parked/<key>/<side>` while another side's is installed. A rename keeps the
/// copy's identity (inode, mtime), so a side's binary is the same file in every round, as an
/// installed toolchain is to a user: caches keyed by the binary's identity (spec 011's import
/// images) can hit across rounds. A copy whose source changed is made again.
fn install_toolchain(
    cache: &Path,
    key: &str,
    side: &str,
    source: &Path,
) -> Result<PathBuf, String> {
    let tc = cache.join("toolchain").join(key);
    let parked_dir = cache.join("toolchain-parked").join(key);
    std::fs::create_dir_all(&parked_dir).map_err(|e| format!("{}: {e}", parked_dir.display()))?;
    std::fs::create_dir_all(cache.join("toolchain")).map_err(|e| e.to_string())?;
    park_toolchain(cache, key)?;
    // The source's path and its `lean` binary's size and modification time: a toolchain rebuilt
    // in place is copied again.
    let lean = source.join("bin").join("lean");
    let stamp = std::fs::metadata(&lean)
        .ok()
        .map(|m| {
            let t = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos());
            format!("{} {t}", m.len())
        })
        .unwrap_or_default();
    let source_id = format!(
        "{} {stamp}",
        source
            .canonicalize()
            .unwrap_or_else(|_| source.to_path_buf())
            .display()
    );
    let slot = side.to_string();
    let parked = parked_dir.join(&slot);
    let current = std::fs::read_to_string(parked.join(SOURCE_MARKER)).ok();
    if current.as_deref().map(str::trim) != Some(source_id.as_str()) {
        remove(&parked)?;
        cow_copy(source, &parked)?;
        std::fs::write(parked.join(SOURCE_MARKER), &source_id).map_err(|e| e.to_string())?;
        std::fs::write(parked.join(SLOT_MARKER), &slot).map_err(|e| e.to_string())?;
    }
    std::fs::rename(&parked, &tc)
        .map_err(|e| format!("{} -> {}: {e}", parked.display(), tc.display()))?;
    Ok(tc)
}

/// Builds `pkg` from its prepared tree on one side, in `<cache>/work/<key>` (the same path for
/// both sides), and moves the tree to `<cache>/trees/<key>/<side>-<round>` afterwards.
pub fn build_side(
    pkg: &Package,
    prepared: &Prepared,
    base_listing: &BTreeMap<String, Stamp>,
    b: &BuildSetup,
) -> Result<SideRun, String> {
    let key = pkg.key();
    let work = b.cache.join("work").join(&key);
    remove(&work)?;
    cow_copy(&prepared.base, &work)?;
    let ws = work.join(&prepared.workspace_rel);
    // DEC-1: each side's toolchain is copied to the same path, named after the package like the
    // work directory (so that it is the same in every run, and a cached reference build matches
    // a later slean build), so what a build embeds of the toolchain's path is the same on both
    // sides: lean.h's assertion strings in C objects, response files, traces.
    let run = std::process::id().to_string();
    let tc = install_toolchain(b.cache, &key, b.side, b.toolchain)?;
    warm_page_cache(&tc)?;
    // FR23: with `--persistent-cache` each A/B mode keeps its own cache home, so each warms its
    // own (run 1 of each mode is the colder one).
    let cache_home = cache_home_for(b.cache, &run, b.side, b.persistent_cache);
    if !b.persistent_cache {
        remove(&cache_home)?;
    }
    std::fs::create_dir_all(&cache_home).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(b.logs).map_err(|e| e.to_string())?;
    let own = b.own_env.clone();
    let mut args = vec!["build".to_string()];
    args.extend(match &prepared.declared {
        Some(declared) => declared.targets(&pkg.targets),
        None => pkg.targets.clone(),
    });
    let pkg_env = pkg.env_pairs()?;
    let mut spec = build_spec(
        &tc.join("bin").join("lake"),
        &args,
        &ws,
        &tc.join("bin"),
        b.jobs,
        &cache_home,
        &pkg_env,
        &own,
        b.cpus,
        b.timeout,
    );
    spec.perf = b.perf;
    if let Some(gb) = pkg.max_rss_gb {
        spec.max_rss_kb = spec.max_rss_kb.max(gb * 1024 * 1024);
    }
    let stdout = b.logs.join(format!("{}-{}.stdout", b.side, b.round));
    let stderr = b.logs.join(format!("{}-{}.stderr", b.side, b.round));
    let started_unix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let o = process::run_split(&spec, &stdout, &stderr)?;
    let reps = replacements(&tc, &work, &prepared.base);
    let outputs = compare::outputs(base_listing, &work, &reps)?;
    // Before the no-op rebuilds: what this build left.
    let packs = Some(super::modules::read_packs(&work, &outputs));
    let text = format!(
        "{}\n{}",
        std::fs::read_to_string(&stdout).unwrap_or_default(),
        std::fs::read_to_string(&stderr).unwrap_or_default()
    );
    let compared = pkg.profiler.then(|| compare::without_the_profilers(&text));
    let log = compare::normalize_log(compared.as_ref().unwrap_or(&text), &reps);
    // FR9: a successful build is followed by two no-op rebuilds in the same tree, which must write
    // nothing; the second measures what Lake itself costs (loading, planning, checking every
    // trace), the first having done what a process does once after a build.
    let noop = if o.exit == Exit::Code(0) {
        let mut changed: Vec<String> = Vec::new();
        let mut first_exit = None;
        let mut last = None;
        for (i, what) in ["noop-first", "noop"].into_iter().enumerate() {
            let before = compare::listing(&work)?;
            let nout = b.logs.join(format!("{}-{}.{what}.stdout", b.side, b.round));
            let nerr = b.logs.join(format!("{}-{}.{what}.stderr", b.side, b.round));
            let n = process::run_split(&spec, &nout, &nerr)?;
            let after = compare::listing(&work)?;
            changed.extend(noop_changes(&before, &after));
            if i == 0 {
                first_exit = Some(n.exit);
            }
            last = Some((n, nout, nerr));
        }
        changed.sort();
        changed.dedup();
        let (n, nout, nerr) = last.expect("two no-op rebuilds");
        let ntext = format!(
            "{}\n{}",
            std::fs::read_to_string(&nout).unwrap_or_default(),
            std::fs::read_to_string(&nerr).unwrap_or_default()
        );
        Some(NoopRun {
            exit: first_exit.filter(|e| *e != Exit::Code(0)).unwrap_or(n.exit),
            usage: n.usage,
            jobs: compare::normalize_log(&ntext, &reps).jobs,
            changed,
        })
    } else {
        None
    };
    let lake = tc.join("bin").join("lake");
    let spec_of = |args: &[String]| {
        let mut s = build_spec(
            &lake,
            args,
            &ws,
            &tc.join("bin"),
            b.jobs,
            &cache_home,
            &pkg_env,
            &own,
            b.cpus,
            b.timeout,
        );
        s.perf = b.perf;
        s
    };
    let probes = if b.lake_probes && o.exit == Exit::Code(0) {
        lake_probes(&ws, &spec, &spec_of, b)?
    } else {
        None
    };
    let (declared, own) = (prepared.declared.as_ref(), &pkg.tests);
    let programs = match b.round == 0 {
        true => {
            let again = b.side == "reference";
            programs::run(declared, own, &spec_of, b.logs, b.side, &reps, again)?
        }
        false => vec![],
    };
    let tree = b
        .cache
        .join("trees")
        .join(&key)
        .join(format!("{}-{}", b.side, b.round));
    remove(&tree)?;
    std::fs::create_dir_all(tree.parent().unwrap()).map_err(|e| e.to_string())?;
    std::fs::rename(&work, &tree).map_err(|e| format!("{}: {e}", tree.display()))?;
    if !b.persistent_cache {
        remove(&cache_home)?;
    }
    // The toolchain goes back to its slot, so the side's next build gets the same binary.
    park_toolchain(b.cache, &key)?;
    Ok(SideRun {
        exit: o.exit,
        usage: o.usage,
        seconds: compare::seconds(&text),
        log,
        outputs,
        packs,
        noop,
        probes,
        programs,
        tree: Some(tree),
        work_resolved: resolved_work(b.cache, &key),
        stdout,
        stderr,
        started_unix,
    })
}

/// spec 031 FR85: [`LakeProbes`] in the built workspace `ws`: `lake setup-file` of the source the
/// reference probed (`b.probe_file`), else [`probe_file`]'s, then the build `build` again after a one-line edit of it, both
/// measured; then the edit undone and `build` run once more, unmeasured. None when no module
/// source is found.
fn lake_probes(
    ws: &Path,
    build: &Spec,
    spec_of: &dyn Fn(&[String]) -> Spec,
    b: &BuildSetup,
) -> Result<Option<LakeProbes>, String> {
    let Some(file) = probe_source(ws, b.probe_file.as_deref()) else {
        return Ok(None);
    };
    let log = |what: &str, ext: &str| b.logs.join(format!("{}-{}.{what}.{ext}", b.side, b.round));
    let run = |spec: &Spec, what: &str| -> Result<ProbeRun, String> {
        let o = process::run_split(spec, &log(what, "stdout"), &log(what, "stderr"))?;
        Ok(ProbeRun {
            exit: o.exit,
            usage: o.usage,
        })
    };
    let name = file.to_string_lossy().to_string();
    let setup_file = run(
        &spec_of(&["setup-file".to_string(), name.clone()]),
        "setup-file",
    )?;
    let path = ws.join(&file);
    let original = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut edited = original.clone();
    edited.extend_from_slice(b"\n-- slean corpus: edit probe\n");
    std::fs::write(&path, &edited).map_err(|e| format!("{}: {e}", path.display()))?;
    let edit = run(build, "edit");
    std::fs::write(&path, &original).map_err(|e| format!("{}: {e}", path.display()))?;
    let undo = run(build, "edit-undone");
    let edit = edit?;
    if let Ok(u) = undo
        && u.exit != Exit::Code(0)
    {
        eprintln!(
            "corpus: {name}: the rebuild after undoing the edit probe exited with {}",
            u.exit
        );
    }
    Ok(Some(LakeProbes {
        file: name,
        setup_file,
        edit,
    }))
}

/// The paths normalized in a side's logs and outputs: its toolchain directory, the build tree and
/// the prepared tree it was copied from (each as given and canonical: Lean and Lake print some
/// paths resolved, and a cache under a symbolic link prints its target). A workspace whose
/// configuration recorded the prepared tree's path (a lakefile that names its own directory)
/// prints that path on both sides.
pub fn replacements(toolchain: &Path, work: &Path, base: &Path) -> Vec<(String, String)> {
    let mut v = Vec::new();
    for (p, token) in [
        (toolchain, "<toolchain>"),
        (work, "<work>"),
        (base, "<base>"),
    ] {
        v.push((p.to_string_lossy().to_string(), token.to_string()));
        if let Ok(c) = p.canonicalize() {
            v.push((c.to_string_lossy().to_string(), token.to_string()));
        }
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR65: both sides get the same number of variables of their own (slean's
    /// switches padded), the side's toolchain first on PATH, and the worker-thread count.
    #[test]
    fn both_sides_build_in_the_same_environment() {
        let t = Duration::from_secs(1);
        let own = vec![("SLEAN_X".to_string(), "1".to_string())];
        let env = vec![("CI".to_string(), "1".to_string())];
        let r = build_spec(
            Path::new("/r/bin/lake"),
            &["build".into()],
            Path::new("/w"),
            Path::new("/r/bin"),
            12,
            Path::new("/c"),
            &env,
            &[],
            None,
            t,
        );
        let s = build_spec(
            Path::new("/s/bin/lake"),
            &["build".into()],
            Path::new("/w"),
            Path::new("/s/bin"),
            12,
            Path::new("/c"),
            &env,
            &own,
            Some("0-11"),
            t,
        );
        let own_vars = |sp: &Spec| {
            sp.env
                .iter()
                .filter(|(k, v)| k.to_string_lossy().starts_with("SLEAN_") && v.is_some())
                .count()
        };
        assert_eq!(own_vars(&r), own_vars(&s));
        let get = |sp: &Spec, k: &str| {
            sp.env
                .iter()
                .rev()
                .find(|(n, _)| n == k)
                .and_then(|(_, v)| v.clone())
                .map(|v| v.to_string_lossy().to_string())
        };
        assert!(get(&r, "PATH").unwrap().starts_with("/r/bin:"));
        assert!(get(&s, "PATH").unwrap().starts_with("/s/bin:"));
        assert_eq!(get(&s, "LEAN_NUM_THREADS").as_deref(), Some("12"));
        assert_eq!(get(&r, "CI").as_deref(), Some("1"));
        assert_eq!(s.program, Path::new("taskset"));
        assert_eq!(r.program, Path::new("/r/bin/lake"));
    }

    /// spec 040 FR65: after what `prepare` does, stock Lake warns of a `lakefile.lean` as in a build from nothing, the
    /// workspace's own and a package's: it says so only while it elaborates the file.
    #[test]
    fn a_prepared_tree_s_configurations_are_elaborated() {
        let Some(lean) = slean_test_env::stock_lean() else {
            return;
        };
        let d = std::env::temp_dir().join(format!("slean-corpus-configs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("dep")).unwrap();
        let package = |name: &str, more: &str| {
            let open = "import Lake\nopen Lake DSL\n";
            format!("{open}package {name} where\n  supportInterpreter := true\n{more}")
        };
        let ws = package(
            "p",
            "require dep from \"dep\"\n@[default_target] lean_lib A\n",
        );
        std::fs::write(d.join("lakefile.lean"), ws).unwrap();
        std::fs::write(d.join("dep/lakefile.lean"), package("dep", "lean_lib D\n")).unwrap();
        std::fs::write(d.join("dep/D.lean"), "def d := 1\n").unwrap();
        std::fs::write(d.join("A.lean"), "import D\ndef a := d\n").unwrap();
        let lake = |args: &[&str]| {
            let mut c = toolchain::users_command(lean.join("bin/lake"));
            let out = c.args(args).current_dir(&d).output().expect("stock Lake");
            let said = String::from_utf8_lossy(&out.stderr) + String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success(), "{said}");
            said.matches("supportInterpreter").count()
        };
        assert_eq!(lake(&["env", "true"]), 2);
        assert!(remove_compiled_configs(&d).unwrap() > 0);
        assert_eq!(lake(&["build"]), 2);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 040 FR65: preparing removes Lake's compiled configurations and a slice's module
    /// outputs, nothing else.
    #[test]
    fn preparing_removes_configs_and_slice_outputs() {
        let d = std::env::temp_dir().join(format!("slean-corpus-prep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Order");
        std::fs::create_dir_all(&lib).unwrap();
        for f in ["Basic.olean", "Basic.ilean", "Basic.trace", "BasicX.olean"] {
            std::fs::write(lib.join(f), "x").unwrap();
        }
        std::fs::create_dir_all(lib.join("Basic")).unwrap();
        for at in [".lake/config/0", ".lake/packages/mathlib/.lake/config/3"] {
            std::fs::create_dir_all(d.join(at)).unwrap();
            std::fs::write(d.join(at).join("lakefile.olean"), "x").unwrap();
        }
        std::fs::write(d.join("lakefile.lean"), "x").unwrap();
        assert_eq!(remove_module_outputs(&d, "Mathlib.Order.Basic").unwrap(), 3);
        assert!(lib.join("BasicX.olean").is_file() && lib.join("Basic").is_dir());
        assert_eq!(remove_compiled_configs(&d).unwrap(), 2);
        assert!(d.join("lakefile.lean").is_file());
        let _ = std::fs::remove_dir_all(&d);
    }
}

#[cfg(test)]
mod retarget_tests {
    use super::*;

    /// spec 040 FR84: a workspace on another Mathlib takes the release Mathlib's revisions for
    /// Mathlib and every dependency Mathlib's manifest lists, gains the ones it lacks, and keeps
    /// its other dependencies.
    #[test]
    fn mathlib_retargeting_takes_the_release_manifest_revisions() {
        let d = std::env::temp_dir().join(format!("slean-retarget-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        std::fs::write(
            d.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packages":[
              {"name":"mathlib","rev":"old","inputRev":"v4.20.0","type":"git"},
              {"name":"batteries","rev":"oldb","type":"git","inherited":true},
              {"name":"mine","rev":"m1","type":"git"}],"name":"law"}"#,
        )
        .unwrap();
        std::fs::write(
            d.join("ref.json"),
            r#"{"version":"1.1.0","packages":[
              {"name":"batteries","rev":"newb","type":"git"},
              {"name":"plausible","rev":"newp","type":"git"}],"name":"mathlib"}"#,
        )
        .unwrap();
        assert_eq!(mathlib_pin(&d).as_deref(), Some("old"));
        retarget_mathlib(&d, MATHLIB_REV, &d.join("ref.json")).unwrap();
        assert_eq!(mathlib_pin(&d).as_deref(), Some(MATHLIB_REV));
        let v: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(d.join("lake-manifest.json")).unwrap())
                .unwrap();
        let rev = |n: &str| {
            v["packages"]
                .as_array()
                .unwrap()
                .iter()
                .find(|p| p["name"] == n)
                .map(|p| {
                    (
                        p["rev"].as_str().unwrap().to_string(),
                        p["inherited"].clone(),
                    )
                })
        };
        assert_eq!(rev("batteries").unwrap().0, "newb");
        assert_eq!(rev("mine").unwrap().0, "m1");
        assert_eq!(
            rev("plausible").unwrap(),
            ("newp".to_string(), serde_json::Value::Bool(true))
        );
        assert_eq!(v["packages"][0]["inputRev"], "v4.20.0");
        let _ = std::fs::remove_dir_all(&d);
    }
}

#[cfg(test)]
mod cache_home_tests {
    /// spec 040 FR78: with `--persistent-cache` a side keeps one XDG cache home across builds;
    /// without it each build has its own.
    #[test]
    fn persistent_cache_homes_are_one_per_side() {
        let c = std::path::Path::new("/c");
        assert_eq!(
            super::cache_home_for(c, "12", "slean", true),
            c.join("cache-home/persistent-slean")
        );
        assert_eq!(
            super::cache_home_for(c, "13", "slean", true),
            super::cache_home_for(c, "12", "slean", true)
        );
        assert_ne!(
            super::cache_home_for(c, "12", "slean", false),
            super::cache_home_for(c, "13", "slean", false)
        );
        assert_ne!(
            super::cache_home_for(c, "12", "reference", true),
            super::cache_home_for(c, "12", "slean", true)
        );
    }
}

#[cfg(test)]
mod page_cache_tests {
    /// spec 040 FR81: warming a toolchain copy reads every regular file under it once (nested
    /// directories included, symbolic links not followed).
    #[test]
    fn warming_reads_every_file_once() {
        let dir = std::env::temp_dir().join(format!("corpus-warm-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("lib/lean/Lean")).unwrap();
        std::fs::write(dir.join("bin-lean"), vec![1u8; 3 << 20]).unwrap();
        std::fs::write(dir.join("lib/lean/Lean/Elab.olean"), vec![2u8; 1000]).unwrap();
        std::fs::write(dir.join("lib/lean/Init.olean"), b"").unwrap();
        crate::util::symlink_any(&dir.join("bin-lean"), &dir.join("lib/link")).unwrap();
        assert_eq!(super::warm_page_cache(&dir).unwrap(), (3 << 20) + 1000);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[cfg(test)]
mod replacement_tests {
    /// spec 040 FR65: a work directory reached through a symbolic link is masked under both its
    /// spellings, since Lean and Lake print some paths resolved.
    #[test]
    fn work_paths_are_masked_through_symbolic_links() {
        let root = std::env::temp_dir().join(format!("corpus-reps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("real/work")).unwrap();
        crate::util::symlink_any(&root.join("real"), &root.join("link")).unwrap();
        let reps = super::replacements(&root.join("tc"), &root.join("link/work"), &root.join("b"));
        let real = root.join("real/work").canonicalize().unwrap();
        let line = format!("error: {}/A.lean: no such file", real.display());
        assert_eq!(
            super::compare::replace_all(&line, &reps),
            "error: <work>/A.lean: no such file"
        );
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 040 FR65: the prepared tree's path, which a workspace's configuration can record
    /// (sparkle's lakefile links `<base>/.lake/build/c_src/*.a`), is masked under both its
    /// spellings too, so one failure printed through a symbolic link on one side and resolved on
    /// the other reads the same.
    #[test]
    fn prepared_tree_paths_are_masked_through_symbolic_links() {
        let root = std::env::temp_dir().join(format!("corpus-reps-base-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("real/base/pkg")).unwrap();
        crate::util::symlink_any(&root.join("real"), &root.join("link")).unwrap();
        let reps = super::replacements(
            &root.join("tc"),
            &root.join("link/work/pkg"),
            &root.join("link/base/pkg"),
        );
        let real = root.join("real/base/pkg").canonicalize().unwrap();
        let via_link = root.join("link/base/pkg");
        for p in [real, via_link] {
            let line = format!("clang: error: no such file: '{}/c_src/libx.a'", p.display());
            assert_eq!(
                super::compare::replace_all(&line, &reps),
                "clang: error: no such file: '<base>/c_src/libx.a'"
            );
        }
        std::fs::remove_dir_all(&root).unwrap();
    }
}

#[cfg(test)]
mod reuse_tests {
    use super::*;

    /// spec 040 FR71: a no-op rebuild's changes are the files it created, changed or deleted, which
    /// both no-op rebuilds (the first, then the measured one) must leave empty.
    #[test]
    fn noop_changes_are_the_files_created_changed_or_deleted() {
        let listing = |entries: &[(&str, compare::Stamp)]| {
            entries
                .iter()
                .map(|(k, v)| (k.to_string(), *v))
                .collect::<BTreeMap<_, _>>()
        };
        let before = listing(&[("a", (1, 1)), ("b", (2, 2)), ("c", (3, 3))]);
        assert!(noop_changes(&before, &before).is_empty());
        let after = listing(&[("a", (1, 1)), ("b", (2, 9)), ("d", (4, 4))]);
        let mut changed = noop_changes(&before, &after);
        changed.sort();
        assert_eq!(changed, ["b", "c", "d"]);
    }

    /// spec 031 FR85: the probed module is the root package's module built last (its newest
    /// trace), at its source beside the workspace's root, else under a library's own source
    /// directory (the shortest path ending with it); slean's side probes the reference's file.
    #[test]
    fn the_probed_module_is_the_one_built_last() {
        let ws = std::env::temp_dir().join(format!("corpus-probe-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&ws);
        let lib = ws.join(".lake/build/lib/lean");
        std::fs::create_dir_all(lib.join("B")).unwrap();
        std::fs::create_dir_all(ws.join("src/B")).unwrap();
        std::fs::write(ws.join("A.lean"), "").unwrap();
        std::fs::write(ws.join("src/B/C.lean"), "").unwrap();
        let old = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
        let new = old + std::time::Duration::from_secs(60);
        for (f, t) in [("A.trace", new), ("B/C.trace", old)] {
            let file = std::fs::File::create(lib.join(f)).unwrap();
            file.set_modified(t).unwrap();
        }
        assert_eq!(probe_file(&ws), Some(PathBuf::from("A.lean")));
        std::fs::File::options()
            .write(true)
            .open(lib.join("B/C.trace"))
            .unwrap()
            .set_modified(new + std::time::Duration::from_secs(60))
            .unwrap();
        assert_eq!(probe_file(&ws), Some(PathBuf::from("src/B/C.lean")));
        // slean's probes measure the reference's file when the workspace has it.
        assert_eq!(
            probe_source(&ws, Some("A.lean")),
            Some(PathBuf::from("A.lean"))
        );
        assert_eq!(
            probe_source(&ws, Some("Missing.lean")),
            Some(PathBuf::from("src/B/C.lean"))
        );
        std::fs::remove_file(ws.join("src/B/C.lean")).unwrap();
        assert_eq!(probe_file(&ws), None);
        let _ = std::fs::remove_dir_all(&ws);
    }

    /// spec 040 FR65, FR79: a byte comparison reuses a cached reference result only from a build
    /// at the same resolved work path (its outputs may record their sources' absolute paths);
    /// out of the box any serves, and a run that counts instructions needs counted ones.
    #[test]
    fn cached_references_serve_byte_comparisons_only_from_the_same_path() {
        let cached = |resolved: Option<&str>, instructions: Option<u64>| SideRun {
            exit: Exit::Code(0),
            usage: Usage {
                wall_s: 0.0,
                user_s: 0.0,
                sys_s: 0.0,
                max_rss_kb: 0,
                major_faults: 0,
                instructions,
                cycles: None,
                load1: None,
                others: None,
                pss_anon_kb: None,
            },
            log: NormalizedLog::default(),
            seconds: BTreeMap::new(),
            outputs: BTreeMap::new(),
            packs: None,
            noop: None,
            probes: None,
            programs: vec![],
            tree: None,
            work_resolved: resolved.map(str::to_string),
            stdout: PathBuf::new(),
            stderr: PathBuf::new(),
            started_unix: 0,
        };
        let here = Some("/x/c/work/p");
        assert!(reference_reusable(&cached(here, None), false, false, here));
        assert!(!reference_reusable(
            &cached(Some("/y/c/work/p"), None),
            false,
            false,
            here
        ));
        assert!(!reference_reusable(&cached(None, None), false, false, here));
        assert!(reference_reusable(&cached(None, None), true, false, here));
        assert!(!reference_reusable(&cached(here, None), true, true, here));
        assert!(reference_reusable(&cached(here, Some(1)), true, true, here));
    }
}

#[cfg(test)]
mod ab_cache_tests {
    /// spec 040 FR83: with `--persistent-cache` an A/B run's two modes keep separate cache homes.
    #[test]
    fn ab_modes_keep_their_own_persistent_caches() {
        let c = std::path::Path::new("/c");
        assert_ne!(
            super::cache_home_for(c, "1", "slean", true),
            super::cache_home_for(c, "1", "slean-ab", true)
        );
        assert_eq!(
            super::cache_home_for(c, "1", "slean-ab", true),
            super::cache_home_for(c, "2", "slean-ab", true)
        );
    }
}

#[cfg(test)]
mod source_lock_tests {
    /// spec 040 FR65: packages that share a checkout (one repository's subdirectories at one
    /// commit) share its fetch lock, so concurrent fetches do not race on it.
    #[test]
    fn subdirectories_of_one_checkout_share_its_fetch_lock() {
        let a = super::source_lock("org--repo@0123456789ab");
        let b = super::source_lock("org--repo@0123456789ab");
        let c = super::source_lock("org--other@0123456789ab");
        assert!(std::sync::Arc::ptr_eq(&a, &b));
        assert!(!std::sync::Arc::ptr_eq(&a, &c));
    }
}

// a binary's identity as its inode (Unix)
#[cfg(all(test, unix))]
mod toolchain_install_tests {
    use std::os::unix::fs::MetadataExt;
    use std::path::Path;

    /// spec 040 FR65: a copy of a tree is as the tree is: each file and directory with its mode and the time of its last change, what may not be written
    /// too, a link as a link, though it leads nowhere. What's there already is written over by none.
    #[test]
    fn a_copy_is_as_its_original() {
        use std::os::unix::fs::PermissionsExt as _;
        let root = std::env::temp_dir().join(format!("corpus-copy-{}", std::process::id()));
        let _ = super::remove(&root);
        let (from, to) = (root.join("from"), root.join("below/to"));
        std::fs::create_dir_all(from.join("shut/empty")).unwrap();
        std::fs::write(from.join("shut/runs"), "a program").unwrap();
        std::fs::write(from.join("read"), "a text").unwrap();
        std::os::unix::fs::symlink("nowhere", from.join("link")).unwrap();
        let day = std::time::Duration::from_secs(86_400);
        let modes = [
            ("read", 0o444),
            ("shut/runs", 0o755),
            ("shut/empty", 0o700),
            ("shut", 0o555),
        ];
        for (days, (file, mode)) in (10_000..).zip(modes) {
            let at = from.join(file);
            let time = std::time::UNIX_EPOCH + day * days;
            std::fs::File::open(&at)
                .unwrap()
                .set_modified(time)
                .unwrap();
            std::fs::set_permissions(&at, std::fs::Permissions::from_mode(mode)).unwrap();
        }
        super::cow_copy(&from, &to).unwrap();
        for (file, mode) in modes {
            let [is, was] = [&to, &from].map(|d| std::fs::metadata(d.join(file)).unwrap());
            assert_eq!(is.permissions().mode() & 0o777, mode, "{file}");
            assert_eq!(is.modified().unwrap(), was.modified().unwrap(), "{file}");
        }
        assert_eq!(
            std::fs::read_to_string(to.join("shut/runs")).unwrap(),
            "a program"
        );
        assert_eq!(
            std::fs::read_link(to.join("link")).unwrap(),
            Path::new("nowhere")
        );
        assert_eq!(std::fs::read_dir(&to).unwrap().count(), 3);
        super::cow_copy(&from.join("link"), &root.join("link")).unwrap();
        assert_eq!(
            std::fs::read_link(root.join("link")).unwrap(),
            Path::new("nowhere")
        );
        assert!(super::cow_copy(&from, &to).is_err());
        super::remove(&root).unwrap();
    }

    /// spec 040 FR65 (DEC-1): each side's toolchain is installed at the one shared path by renaming
    /// its own copy in, so a side's binary keeps its identity (inode) from round to round, as an
    /// installed toolchain does for a user, while the other side's copy is parked; a source that
    /// changed is copied again.
    #[test]
    fn each_side_keeps_its_toolchain_binary_across_rounds() {
        let root = std::env::temp_dir().join(format!("corpus-tc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (name, body) in [("ref", "stock"), ("sl", "slean")] {
            std::fs::create_dir_all(root.join(name).join("bin")).unwrap();
            std::fs::write(root.join(name).join("bin/lean"), body).unwrap();
        }
        let cache = root.join("cache");
        let ino = |p: &std::path::Path| std::fs::metadata(p.join("bin/lean")).unwrap().ino();
        // As a build does: install, build (read the binary), park.
        let install = |side: &str, src: &str| {
            let t = super::install_toolchain(&cache, "k", side, &root.join(src)).unwrap();
            assert_eq!(t, cache.join("toolchain/k"));
            let i = ino(&t);
            let body = std::fs::read_to_string(t.join("bin/lean")).unwrap();
            super::park_toolchain(&cache, "k").unwrap();
            assert!(!t.exists());
            (i, body)
        };
        let (r0, body) = install("reference", "ref");
        assert_eq!(body, "stock");
        let (s0, body) = install("slean", "sl");
        assert_eq!(body, "slean");
        // Round 2: the same files come back.
        assert_eq!(install("reference", "ref").0, r0);
        assert_eq!(install("slean", "sl").0, s0);
        assert_eq!(install("slean", "sl").0, s0);
        // A rebuilt source is copied again.
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(root.join("sl/bin/lean"), "slean, rebuilt").unwrap();
        assert_eq!(install("slean", "sl").1, "slean, rebuilt");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
