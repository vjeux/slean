//! spec 043 FR16, FR17 (phase 3): `lake build`'s cut-off across files. A workspace module whose
//! build trace changed only through its imports keeps its outputs, not elaborated again, when
//! nothing its last build read of its imports' state (`reads`, slean-lean's `reuse::cross`) is
//! what this build changed of them.
//!
//! Each workspace module has a directory of its own in the cache (`$XDG_CACHE_HOME/slean/xfile/
//! <file>/`, [`xdir`]): its `lean` leaves its reads and its exports' digest there (the run's
//! `SLEAN_INTERNAL_IMPORT_READS`), and Lake its outputs (the trace's `outputs`, as its last build
//! left them) and the digest of the outputs of every module of its import closure that build saw
//! (`build`). A rebuild of a module diffs its exports before and after ([`after_compile`]): what
//! the module's importers may read differently now (the import delta, FR14).
//!
//! A module is cut off ([`try_cut`]) when, its trace's inputs other than its imports unchanged:
//! its directory holds the reads of the build that wrote its outputs; the closure that build saw
//! is the closure as it was before this build (each module's outputs before this build rewrote
//! them); every module of the closure whose outputs this build changed has its delta; and no read
//! sees anything the deltas list (`reuse::cross::conflict`). Its trace is then written for its new
//! inputs, its outputs and log kept, as an up-to-date module's: its importers check it again in
//! turn. Anything not known fails closed: the module is elaborated as Lake elaborates it.
//! It is off ([`enabled`]), and is being deleted. `SLEAN_LOG=incr` says what was decided and why.

use slean_lean::reuse::cross::{self, ExportDigest};
use slean_lean::reuse::fast::Changed;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

/// A module's outputs (the `outputs` of its trace), as JSON text.
type Outputs = Option<Arc<str>>;

/// The file Lake keeps in a module's directory: the module's outputs as its last build left them
/// and the closure digest that build saw.
const BUILD_FILE: &str = "build";

/// The versions of a module's files its directory keeps besides the current one (spec 043
/// FR18), by its outputs: enough for an edit and its revert, a branch and its base.
const VERSIONS: usize = 4;

fn log(what: &str) {
    slean_base::logln!("incr", "slean incr: {what}");
}

/// Whether the cut-off is on: never. It kept a module whose compiled code had folded an imported
/// definition's value in, after that value changed, and `native_decide` proved `False` by that code
/// (tests/stale_code.rs). Nothing turns it back on: main deletes it.
pub fn enabled() -> bool {
    false
}

/// The cache directory of the workspace module `lean_file` (none for a package's module, under
/// `.lake/packages/`).
pub fn xdir(lean_file: &str) -> Option<PathBuf> {
    if !enabled() || lean_file.contains("/.lake/packages/") {
        return None;
    }
    cross::module_dir(lean_file)
}

/// A module rebuilt in this build: its outputs before and after, and what it changed of what
/// its importers can read (`Err` with why when that is not known).
struct Rebuilt {
    before: Outputs,
    after: Arc<str>,
    delta: Result<Arc<Changed>, String>,
}

#[derive(Default)]
struct State {
    /// The outputs of each module whose trace this build rewrote, as they were before it did, by
    /// trace file (`None`: it had no trace).
    pre: HashMap<PathBuf, Outputs>,
    /// The exports of the modules being rebuilt, as their last build left them (`None` when not
    /// known), by trace file.
    old_exports: HashMap<PathBuf, Option<ExportDigest>>,
    /// The modules this build rebuilt, by trace file.
    rebuilt: HashMap<PathBuf, Rebuilt>,
    /// Each module's outputs now, read once its job is done (a module's trace is written by its
    /// own job only, before any importer is decided), updated when this build rewrites it.
    now: HashMap<PathBuf, Outputs>,
    /// Each module's trace file, by its name (as a setup's `importArts` names it), for every
    /// module this build fetched (a module's imports are fetched before it).
    traces: HashMap<String, PathBuf>,
}

fn state() -> std::sync::MutexGuard<'static, State> {
    static S: OnceLock<Mutex<State>> = OnceLock::new();
    S.get_or_init(Default::default)
        .lock()
        .unwrap_or_else(|e| e.into_inner())
}

/// The trace record at `trace`: in its module's pack (spec 031 FR117), else Lake's file.
fn record(trace: &Path) -> Option<serde_json::Value> {
    let bytes = match slean_pack::lake_traces::get(trace) {
        Some(r) => r.data,
        None => std::fs::read(trace).ok()?,
    };
    serde_json::from_slice(&bytes).ok()
}

/// The `outputs` of the trace record at `trace`, as JSON text.
fn record_outputs(trace: &Path) -> Outputs {
    Some(Arc::from(record(trace)?.get("outputs")?.to_string()))
}

/// The modules' outputs before this build rewrote their traces and now, in one pass over the
/// table (the records not read yet are read outside it).
fn outputs_of(modules: &[(String, PathBuf)]) -> Vec<(Outputs, Outputs)> {
    let missing: Vec<PathBuf> = {
        let s = state();
        modules
            .iter()
            .filter(|(_, t)| !s.now.contains_key(t))
            .map(|(_, t)| t.clone())
            .collect()
    };
    let read: Vec<(PathBuf, Outputs)> = missing
        .into_iter()
        .map(|t| {
            let o = record_outputs(&t);
            (t, o)
        })
        .collect();
    let mut s = state();
    for (t, o) in read {
        s.now.entry(t).or_insert(o);
    }
    modules
        .iter()
        .map(|(_, t)| {
            let now = s.now.get(t).cloned().flatten();
            let before = match s.pre.get(t) {
                Some(o) => o.clone(),
                None => now.clone(),
            };
            (before, now)
        })
        .collect()
}

/// The module `name` (as a setup's `importArts` names it) has the trace file `trace`: every module
/// a build fetches says so, before the modules that import it are decided.
pub fn register(name: &str, trace: &Path) {
    let mut s = state();
    if !s.traces.contains_key(name) {
        s.traces.insert(name.to_string(), trace.to_path_buf());
    }
}

/// The modules of the import closure a setup file names (`importArts`), with their trace files:
/// `None` when one of them was not fetched by this build.
fn closure(setup: &Path) -> Option<Vec<(String, PathBuf)>> {
    let text = std::fs::read(setup).ok()?;
    let v: serde_json::Value = serde_json::from_slice(&text).ok()?;
    let names: Vec<String> = v.get("importArts")?.as_object()?.keys().cloned().collect();
    let s = state();
    let mut out = Vec::with_capacity(names.len());
    for module in names {
        let t = s.traces.get(&module)?.clone();
        out.push((module, t));
    }
    drop(s);
    out.sort();
    Some(out)
}

/// The digest of a closure's modules with their outputs.
fn closure_fp<'a>(
    modules: &[(String, PathBuf)],
    outputs: impl Iterator<Item = &'a Outputs>,
) -> Option<u128> {
    let mut h = blake3::Hasher::new();
    for ((m, _), o) in modules.iter().zip(outputs) {
        h.update(m.as_bytes());
        h.update(&[0]);
        h.update(o.as_ref()?.as_bytes());
        h.update(&[0]);
    }
    Some(u128::from_le_bytes(
        h.finalize().as_bytes()[..16].try_into().ok()?,
    ))
}

/// The module's `build` file: its outputs and the closure digest its last build saw.
fn read_build(dir: &Path) -> Option<(String, u128)> {
    let v: serde_json::Value =
        serde_json::from_slice(&std::fs::read(dir.join(BUILD_FILE)).ok()?).ok()?;
    Some((
        v.get("outputs")?.as_str()?.to_string(),
        u128::from_str_radix(v.get("closure")?.as_str()?, 16).ok()?,
    ))
}

fn write_build(dir: &Path, outputs: &str, closure: u128) {
    let v = serde_json::json!({ "outputs": outputs, "closure": format!("{closure:032x}") });
    let tmp = dir.join(format!("{BUILD_FILE}.tmp.{}", std::process::id()));
    if std::fs::write(&tmp, v.to_string()).is_ok() {
        let _ = std::fs::rename(&tmp, dir.join(BUILD_FILE));
    }
}

/// The suffix of the files of the version whose outputs are `outputs` (spec 043 FR18).
fn version_of(outputs: &str) -> String {
    let h = blake3::hash(outputs.as_bytes());
    h.as_bytes()[..8]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// `from` linked (else copied) to `to`, through a name of its own renamed into place: a run
/// replaces the directory's files by new ones (`lean_env` removes them first), never in place.
fn copy_into(from: &Path, to: &Path) -> bool {
    let tmp = to.with_extension(format!("tmp.{}", std::process::id()));
    let _ = std::fs::remove_file(&tmp);
    if (std::fs::hard_link(from, &tmp).is_ok() || std::fs::copy(from, &tmp).is_ok())
        && std::fs::rename(&tmp, to).is_ok()
    {
        return true;
    }
    let _ = std::fs::remove_file(&tmp);
    false
}

/// spec 043 FR18: the directory's files kept as the version whose outputs are `outputs` (its
/// reads and exports only when `fresh`, a build's, or when not kept yet), the oldest versions
/// past [`VERSIONS`] removed.
fn keep_version(dir: &Path, outputs: &str, fresh: bool) {
    let v = version_of(outputs);
    for f in [cross::READS_FILE, cross::EXPORTS_FILE, BUILD_FILE] {
        let src = dir.join(f);
        let dst = dir.join(format!("{f}.{v}"));
        if f != BUILD_FILE && !fresh && dst.exists() {
            continue;
        }
        if src.exists() && !copy_into(&src, &dst) {
            return;
        }
    }
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let prefix = format!("{BUILD_FILE}.");
    let mut kept: Vec<(std::time::SystemTime, String)> = entries
        .filter_map(|e| {
            let e = e.ok()?;
            let name = e.file_name().into_string().ok()?;
            let v = name.strip_prefix(&prefix)?;
            (v.len() == 16 && v.bytes().all(|b| b.is_ascii_hexdigit())).then_some(())?;
            Some((e.metadata().ok()?.modified().ok()?, v.to_string()))
        })
        .collect();
    kept.sort_by(|a, b| b.cmp(a));
    for (_, old) in kept.into_iter().skip(VERSIONS) {
        for f in [cross::READS_FILE, cross::EXPORTS_FILE, BUILD_FILE] {
            let _ = std::fs::remove_file(dir.join(format!("{f}.{old}")));
        }
    }
}

/// spec 043 FR18: the version whose outputs are `outputs` made current again (its files copied
/// back), when the directory keeps it whole.
fn restore_version(dir: &Path, outputs: &str) -> bool {
    let v = version_of(outputs);
    let files = [cross::READS_FILE, cross::EXPORTS_FILE, BUILD_FILE];
    if !files.iter().all(|f| dir.join(format!("{f}.{v}")).exists()) {
        return false;
    }
    files
        .iter()
        .all(|f| copy_into(&dir.join(format!("{f}.{v}")), &dir.join(f)))
}

/// The exports of the version whose outputs are `outputs`: the directory's own when its build
/// is that version, else the version kept (spec 043 FR18).
fn exports_of(dir: &Path, outputs: &str) -> Option<ExportDigest> {
    let file = match read_build(dir) {
        Some((built, _)) if built == outputs => dir.join(cross::EXPORTS_FILE),
        _ => dir.join(format!("{}.{}", cross::EXPORTS_FILE, version_of(outputs))),
    };
    ExportDigest::decode(&std::fs::read(file).ok()?)
}

/// Before the cache is asked for the outputs of the module of `trace`: its outputs as they were
/// (spec 043 FR18).
pub fn before_fetch(trace: &Path) {
    let before = record_outputs(trace);
    state().pre.entry(trace.to_path_buf()).or_insert(before);
}

/// After the cache restored the outputs of the module of `trace` (its source `lean_file`): when
/// they are another version than they were, what that changed of what its importers can read,
/// from the two versions' exports its directory keeps, and the restored version's files made
/// current again (spec 043 FR18).
pub fn after_fetch(trace: &Path, lean_file: &str) {
    let Some(after) = record_outputs(trace) else {
        return;
    };
    let before = {
        let mut s = state();
        s.now.insert(trace.to_path_buf(), Some(after.clone()));
        s.pre.get(trace).cloned().flatten()
    };
    if before.as_deref() == Some(&*after) {
        return;
    }
    let dir = xdir(lean_file);
    let delta = match &dir {
        None => Err("not a workspace module".to_string()),
        Some(d) => match (
            before.as_deref().and_then(|b| exports_of(d, b)),
            exports_of(d, &after),
        ) {
            (Some(o), Some(n)) => cross::delta(&o, &n).map(Arc::new),
            (None, _) => Err("no exports of the version it replaced".to_string()),
            (_, None) => Err("no exports of the version restored".to_string()),
        },
    };
    match &delta {
        Ok(d) => log(&format!(
            "{lean_file}: restored from the cache; {} constants and {} extensions changed",
            d.consts.len(),
            d.exts.len()
        )),
        // not a Lean exception
        Err(why) => log(&format!(
            "{lean_file}: restored from the cache; its importers rebuild: {why}"
        )),
    }
    if let Some(d) = &dir
        && !restore_version(d, &after)
    {
        // No version of its own to stand for the restored outputs: the directory claims none.
        let _ = std::fs::remove_file(d.join(BUILD_FILE));
    }
    state().rebuilt.insert(
        trace.to_path_buf(),
        Rebuilt {
            before,
            after,
            delta,
        },
    );
}

/// Before the module of `trace` is rebuilt: its outputs as they were, and its exports as its
/// last build left them when the directory is that build's.
pub fn before_compile(trace: &Path, lean_file: &str) {
    let before = record_outputs(trace);
    let old = xdir(lean_file).and_then(|dir| exports_of(&dir, before.as_deref()?));
    let mut s = state();
    s.pre.entry(trace.to_path_buf()).or_insert(before);
    s.old_exports.insert(trace.to_path_buf(), old);
}

/// The variable a module's `lean` gets for its reads and exports (its directory, made), unless
/// the run loads native code (`native`: precompiled imports, plugins, shared libraries), whose
/// reads of its imports' code no recording sees: such a module is never cut off.
pub fn lean_env(lean_file: &str, native: bool) -> Option<(&'static str, String)> {
    let dir = xdir(lean_file)?;
    // A directory another build left: this run's files replace them, or none are there.
    for f in [cross::READS_FILE, cross::EXPORTS_FILE, BUILD_FILE] {
        let _ = std::fs::remove_file(dir.join(f));
    }
    if native {
        log(&format!(
            "{lean_file}: never cut off: its run loads native code"
        ));
        return None;
    }
    std::fs::create_dir_all(&dir).ok()?;
    Some((cross::VAR, "1".to_string()))
}

/// After the module of `trace` was rebuilt (its new trace written): what it changed of what its
/// importers can read, and its directory's `build` file.
pub fn after_compile(trace: &Path, lean_file: &str, setup: &Path) {
    let Some(after) = record_outputs(trace) else {
        return;
    };
    state().now.insert(trace.to_path_buf(), Some(after.clone()));
    let (before, old) = {
        let mut s = state();
        (
            s.pre.get(trace).cloned().flatten(),
            s.old_exports.remove(trace).flatten(),
        )
    };
    let dir = xdir(lean_file);
    let new = dir
        .as_ref()
        .and_then(|d| ExportDigest::decode(&std::fs::read(d.join(cross::EXPORTS_FILE)).ok()?));
    let delta = if before.as_deref() == Some(&*after) {
        Ok(Arc::new(Changed::default()))
    } else {
        match (&old, &new) {
            (Some(o), Some(n)) => cross::delta(o, n).map(Arc::new),
            (None, _) => Err("no exports of its last build".to_string()),
            (_, None) => Err("no exports of this build".to_string()),
        }
    };
    if let Err(why) = &delta {
        log(&format!(
            "{lean_file}: rebuilt; its importers rebuild: {why}"
        ));
    } else if let Ok(d) = &delta {
        log(&format!(
            "{lean_file}: rebuilt; {} constants and {} extensions changed",
            d.consts.len(),
            d.exts.len()
        ));
    }
    if let Some(dir) = &dir
        && let Some(modules) = closure(setup)
    {
        let outs = outputs_of(&modules);
        if let Some(fp) = closure_fp(&modules, outs.iter().map(|(_, now)| now)) {
            write_build(dir, &after, fp);
            if new.is_some() {
                keep_version(dir, &after, true);
            }
        }
    }
    state().rebuilt.insert(
        trace.to_path_buf(),
        Rebuilt {
            before,
            after,
            delta,
        },
    );
}

/// The trace inputs other than the module's imports (`deps`'s `imports`): what must not have
/// changed for a cut-off.
fn inputs_but_imports(v: &serde_json::Value) -> serde_json::Value {
    fn strip(v: &serde_json::Value) -> serde_json::Value {
        match v {
            serde_json::Value::Array(a) => serde_json::Value::Array(
                a.iter()
                    .filter(|e| {
                        !e.as_array()
                            .and_then(|p| p.first())
                            .and_then(|c| c.as_str())
                            .is_some_and(|c| c == "imports")
                    })
                    .map(strip)
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    strip(v.get("inputs").unwrap_or(&serde_json::Value::Null))
}

/// Merges `b` into `a`.
fn merge(a: &mut Changed, b: &Changed) {
    for (&n, &p) in &b.consts {
        a.constant(n, p);
    }
    a.const_set |= b.const_set;
    for (&e, keys) in &b.exts {
        a.extension(e, keys.clone());
    }
    a.positional.extend(b.positional.iter().copied());
    for (k, n) in &b.names {
        a.names.entry(*k).or_insert_with(|| n.clone());
    }
}

/// Whether the module of `trace` (its source `lean_file`, its setup file `setup`) may keep its
/// outputs although its dependencies' trace changed: `new_meta` is the trace it would get (its
/// new inputs with its outputs and log kept, as JSON text). `Ok` with the digest of its closure
/// as it now stands for it (for [`after_cut`]), `Err` with why not.
pub fn may_cut(
    trace: &Path,
    lean_file: &str,
    setup: &Path,
    new_meta: &str,
) -> Result<u128, String> {
    let dir = xdir(lean_file).ok_or("not a workspace module")?;
    let saved = record(trace).ok_or("no trace")?;
    let outputs = saved.get("outputs").ok_or("no outputs")?.to_string();
    let new: serde_json::Value = serde_json::from_str(new_meta).map_err(|e| e.to_string())?;
    if inputs_but_imports(&saved) != inputs_but_imports(&new) {
        return Err("inputs other than its imports changed".into());
    }
    let (built, closure_seen) = read_build(&dir).ok_or("no record of its last build")?;
    if built != outputs {
        return Err("its directory is not its last build's".into());
    }
    let modules = closure(setup).ok_or("an import this build did not fetch")?;
    let outs = outputs_of(&modules);
    if closure_fp(&modules, outs.iter().map(|(before, _)| before))
        .ok_or("an import without a trace")?
        != closure_seen
    {
        return Err("its imports changed before this build".into());
    }
    let (text, reads) =
        cross::read_reads(&dir.join(cross::READS_FILE)).ok_or("no reads of its last build")?;
    let source = std::fs::read(lean_file).map_err(|e| e.to_string())?;
    if cross::text_fp(&source) != text {
        return Err("its text changed".into());
    }
    if let Some(why) = &reads.poisoned {
        return Err(format!("its last build {why}"));
    }
    if let Some(f) = cross::file_changed(&reads) {
        return Err(format!("{f}, which its last build read, changed"));
    }
    let mut changed = Changed::default();
    let mut through = Vec::new();
    {
        let s = state();
        for ((m, t), (before, now)) in modules.iter().zip(&outs) {
            if before == now {
                continue;
            }
            let r = s
                .rebuilt
                .get(t)
                .ok_or_else(|| format!("{m} changed without a rebuild here"))?;
            if &r.before != before || Some(&r.after) != now.as_ref() {
                return Err(format!("{m}'s delta is not this build's"));
            }
            match &r.delta {
                Ok(d) => merge(&mut changed, d),
                Err(why) => return Err(format!("{m}: {why}")), // not a Lean exception
            }
            through.push(m.clone());
        }
    }
    if let Some(r) = cross::conflict(&reads, &changed) {
        return Err(format!(
            "it read {}, which {} changed",
            slean_lean::reuse::fast::read_name(&r, &changed),
            through.join(", ")
        ));
    }
    log(&format!(
        "{lean_file}: cut off ({} reads, through {})",
        reads.reads.len(),
        through.join(", ")
    ));
    closure_fp(&modules, outs.iter().map(|(_, now)| now))
        .ok_or_else(|| "an import without a trace".into())
}

/// After the module of `trace` was cut off and its trace written: its directory's `build` file
/// for the closure it now stands for (`closure`, [`may_cut`]'s), its outputs kept as they were.
pub fn after_cut(trace: &Path, lean_file: &str, closure: u128) {
    let outputs = record_outputs(trace);
    {
        let mut s = state();
        s.pre.entry(trace.to_path_buf()).or_insert(outputs.clone());
        s.now.insert(trace.to_path_buf(), outputs.clone());
    }
    if let (Some(dir), Some(outputs)) = (xdir(lean_file), outputs) {
        write_build(&dir, &outputs, closure);
        keep_version(&dir, &outputs, false);
    }
}
