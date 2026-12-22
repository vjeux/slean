//! spec 031 FR105: whether a module's build is path-independent, so that Lake's artifact cache
//! may hold its outputs for the package's other checkouts and worktrees. Three conditions:
//! - its run observed nothing of the workspace (slean-rt-core's `observe`, armed by
//!   `SLEAN_INTERNAL_OBSERVE` in the run, wherever it runs: a session of the session server or of a
//!   lake worker, or by itself: no current directory, no value naming the workspace, no process
//!   spawned);
//! - its log holds nothing above trace level (a module restored from the cache replays no log, as
//!   in stock Lake);
//! - none of its outputs holds the workspace's directory, as written or canonical.
//!
//! The workspace's files the run read (Mathlib's linters read `Mathlib.lean`, a widget's
//! `include_str` its JavaScript) are saved beside the cache's entry, by relative path and content
//! hash. A checkout restores the entry only when each of them has the same content in it.
//! `SLEAN_LAKE_SHARE=1` asks for it: without it a build saves no module so and restores none saved
//! so ([`enabled`]).

#![forbid(unsafe_code)]

use lean_obj::{Obj, Value as _};
use lean_types::init::system::file_path::FilePathApi as _;

/// Whether modules are shared across checkouts: only when asked for, with `SLEAN_LAKE_SHARE=1`. A
/// module's build depends on what its run does not record (whether a file is there, a variable's
/// value, a file outside the workspace, a file it wrote): a checkout got another's results.
pub(crate) fn enabled() -> bool {
    std::env::var_os("SLEAN_LAKE_SHARE").is_some_and(|v| v == "1")
}

/// Whether the Lake cache at `cache` (its directory) takes this build's saves: its `artifacts`
/// and `outputs` directories made and a file written in each, once per directory a process. A
/// build that never asked for the artifact cache saves its modules for other checkouts only where
/// the cache can be written; elsewhere (a read-only home) it builds as Lake does and shares
/// nothing. GitHub #3: every build with a read-only `$HOME` failed with `failed to cache artifact
/// … Permission denied`, which stock Lake, writing no cache unless asked, never reports.
pub(crate) fn cache_writable(cache: &std::path::Path) -> bool {
    static SEEN: slean_base::sync::Mutex<Vec<(std::path::PathBuf, bool)>> =
        slean_base::sync::Mutex::new(Vec::new());
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, w)) = seen.iter().find(|(d, _)| d == cache) {
        return *w;
    }
    let takes = |dir: std::path::PathBuf| {
        let probe = dir.join(format!(".slean-probe.{}", std::process::id()));
        let ok = std::fs::create_dir_all(&dir).is_ok() && std::fs::write(&probe, b"").is_ok();
        let _ = std::fs::remove_file(&probe);
        ok
    };
    let w = takes(cache.join("artifacts")) && takes(cache.join("outputs"));
    seen.push((cache.to_path_buf(), w));
    w
}

thread_local! {
    /// The workspace whose module this thread is building, when its run is to record what it
    /// observes ([`observing_in`]).
    static OBSERVING: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Runs `f` (a module's build) with its run recording what it observes of the workspace `root`
/// ([`observing`]); `None`: no record.
pub(crate) fn observing_in<T>(root: Option<String>, f: impl FnOnce() -> T) -> T {
    let before = OBSERVING.with(|o| o.replace(root));
    let r = f();
    OBSERVING.with(|o| *o.borrow_mut() = before);
    r
}

/// The workspace the module this thread is building records what it observes of, if any.
pub(crate) fn observing() -> Option<String> {
    OBSERVING.with(|o| o.borrow().clone())
}

/// What a module's run left in its record (slean-rt-core's `observe::finish`), taken: the observed
/// values' bits and the workspace's files read; `None` when the run left none.
fn take_observed(root: &std::path::Path, source: &str) -> Option<(u32, Vec<(String, u64)>)> {
    let f = slean_rt::observe::result_file(root, std::path::Path::new(source));
    let text = std::fs::read_to_string(&f).ok()?;
    let _ = std::fs::remove_file(&f);
    let v: serde_json::Value = serde_json::from_str(&text).ok()?;
    let bits = u32::try_from(v.get("bits")?.as_u64()?).ok()?;
    let reads = v
        .get("reads")?
        .as_array()?
        .iter()
        .map(|r| {
            let path = r.get(0)?.as_str()?.to_string();
            let hash = u64::from_str_radix(r.get(1)?.as_str()?, 16).ok()?;
            Some((path, hash))
        })
        .collect::<Option<Vec<_>>>()?;
    Some((bits, reads))
}

/// Whether the module `m`, just built (its log's entries from `log_pos` on), may be saved in the
/// artifact cache for the package's other checkouts: the workspace's files its run read when it
/// may, `None` when not.
pub(crate) fn shareable(
    jm: &crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    log_pos: usize,
) -> Option<Vec<(String, u64)>> {
    let source = lean_types::init::system::file_path::FilePath::cast_ref(
        presetup.ctor().expect("a ModulePreSetup").field(3),
    )
    .to_string();
    let ws = jm.ctx.ctor().expect("a BuildContext").field(1).clone();
    let dir = std::path::PathBuf::from(crate::config::workspace::dir(&ws).to_string().as_str());
    let observed = take_observed(&dir, source.as_str());
    let Some((_, reads)) = observed.clone().filter(|o| o.0 == 0) else {
        slean_base::logln!(
            "lake-share",
            "keep {} (observed {:?})",
            source.as_str(),
            observed.map(|o| o.0)
        );
        return None;
    };
    if jm.log.above_trace_from(log_pos) {
        slean_base::logln!("lake-share", "keep {} (its log)", source.as_str());
        return None;
    }
    let mut roots: Vec<Vec<u8>> = Vec::new();
    for r in [Some(dir.clone()), std::fs::canonicalize(&dir).ok()]
        .into_iter()
        .flatten()
    {
        let b = r.as_os_str().as_encoded_bytes().to_vec();
        if r.is_absolute() && b.len() > 1 && !roots.contains(&b) {
            roots.push(b);
        }
    }
    if roots.is_empty() {
        return None;
    }
    let files = outputs(m);
    for f in &files {
        let Ok(bytes) = std::fs::read(f) else {
            continue;
        };
        // spec 031 FR105, spec 017 FR60: exclude a `.slean` pack's trailing `LakeTraces` slot
        // (Lake's local `.trace`, whose `cmd_log` records a `LEAN_PATH` naming the workspace),
        // matching stock Lake where `<Mod>.trace` is not in `outputs`.
        let scan = &bytes[..slean_pack::lake_traces::module_payload_end(&bytes)];
        if roots
            .iter()
            .any(|r| memchr::memmem::find(scan, r).is_some())
        {
            slean_base::logln!(
                "lake-share",
                "keep {} ({} names the workspace)",
                source.as_str(),
                f.display()
            );
            return None;
        }
    }
    slean_base::logln!(
        "lake-share",
        "share {} ({} reads)",
        source.as_str(),
        reads.len()
    );
    Some(reads)
}

/// The file beside the artifact cache's entry for `input_hash` in the package `pkg`'s scope that
/// holds the workspace's files its build read.
fn reads_file(
    jm: &crate::build::job_m::JobM<'_>,
    pkg: &Obj,
    input_hash: u64,
) -> std::path::PathBuf {
    let scope = crate::config::package::cache_scope(pkg.clone());
    let outputs = crate::config::cache::own_outputs_file(jm.lake_cache(), scope, input_hash);
    let mut f = std::path::PathBuf::from(outputs.to_string().as_str()).into_os_string();
    f.push(".slean-reads");
    std::path::PathBuf::from(f)
}

/// Saves beside the artifact cache's entry for `input_hash` the workspace's files its build read,
/// which also marks the entry as one shared across checkouts.
pub(crate) fn write_reads(
    jm: &crate::build::job_m::JobM<'_>,
    pkg: &Obj,
    input_hash: u64,
    reads: &[(String, u64)],
) {
    let f = reads_file(jm, pkg, input_hash);
    let json: Vec<serde_json::Value> = reads
        .iter()
        .map(|(p, h)| serde_json::json!([p, format!("{h:016x}")]))
        .collect();
    let tmp = f.with_extension(format!("slean-reads.tmp{}", std::process::id()));
    if std::fs::write(&tmp, serde_json::json!({ "reads": json }).to_string())
        .and_then(|()| std::fs::rename(&tmp, &f))
        .is_err()
    {
        let _ = std::fs::remove_file(&tmp);
        let _ = std::fs::remove_file(&f);
    }
}

/// Whether the artifact cache's entry for `input_hash` may be restored here: an entry not shared
/// across checkouts (Lake's own, its setting on), or one shared while sharing is on whose build's
/// files this workspace holds with the content it read.
pub(crate) fn reads_match(jm: &crate::build::job_m::JobM<'_>, pkg: &Obj, input_hash: u64) -> bool {
    let Ok(text) = std::fs::read_to_string(reads_file(jm, pkg, input_hash)) else {
        return true;
    };
    if !enabled() {
        return false;
    }
    let Some(reads) = serde_json::from_str::<serde_json::Value>(&text)
        .ok()
        .and_then(|v| v.get("reads")?.as_array().cloned())
    else {
        return false;
    };
    let ws = jm.ctx.ctor().expect("a BuildContext").field(1).clone();
    let dir = std::path::PathBuf::from(crate::config::workspace::dir(&ws).to_string().as_str());
    reads.iter().all(|r| {
        let (Some(p), Some(h)) = (
            r.get(0).and_then(|p| p.as_str()),
            r.get(1).and_then(|h| h.as_str()),
        ) else {
            return false;
        };
        let same = u64::from_str_radix(h, 16).ok() == content_hash(&dir.join(p));
        if !same {
            slean_base::logln!(
                "lake-share",
                "unrestored: {p} differs from the cached build's"
            );
        }
        same
    })
}

/// [`slean_rt::observe::content_hash`] of a file, remembered by its size and modification time
/// (Mathlib's 400 modules read `Mathlib.lean`).
fn content_hash(p: &std::path::Path) -> Option<u64> {
    static SEEN: slean_base::sync::Mutex<
        Vec<(std::path::PathBuf, u64, std::time::SystemTime, u64)>,
    > = slean_base::sync::Mutex::new(Vec::new());
    let meta = std::fs::metadata(p).ok()?;
    let (len, mtime) = (meta.len(), meta.modified().ok()?);
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(e) = seen.iter().find(|e| e.0 == p && e.1 == len && e.2 == mtime) {
        return Some(e.3);
    }
    let h = slean_rt::observe::content_hash(p)?;
    seen.retain(|e| e.0 != p);
    seen.push((p.to_path_buf(), len, mtime, h));
    Some(h)
}

/// The module's output files: its `.olean` parts or its own `.slean`, `.ilean`, IR and C.
fn outputs(m: &Obj) -> Vec<std::path::PathBuf> {
    use crate::config::module as md;
    let path = |f: lean_types::init::system::file_path::FilePath| {
        std::path::PathBuf::from(f.to_string().as_str())
    };
    let olean = path(md::olean_file(m.clone()));
    let mut files = vec![
        olean.with_extension("olean.server"),
        olean.with_extension("olean.private"),
        olean,
        path(md::ilean_file(m.clone())),
        path(md::ir_file(m.clone())),
        path(md::c_file(m.clone())),
    ];
    files.extend(crate::build::native_slean::own_file(m));
    files
}

#[cfg(test)]
mod tests {
    /// spec 031 FR105: a build that never asked for the artifact cache shares its modules only
    /// through a cache it can write: a read-only directory (a read-only home's cache) takes no
    /// save, so the build builds as Lake does (GitHub #3), and a writable one does.
    #[cfg(unix)]
    #[test]
    fn a_cache_that_cannot_be_written_takes_no_share() {
        use std::os::unix::fs::PermissionsExt as _;
        let d = std::env::temp_dir().join(format!("slean-lake-share-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("home")).unwrap();
        assert!(super::cache_writable(&d.join("rw/.cache/lake")));
        std::fs::set_permissions(d.join("home"), std::fs::Permissions::from_mode(0o555)).unwrap();
        // Root writes anywhere: the read-only case says nothing then.
        let root = std::fs::write(d.join("home/x"), b"").is_ok();
        assert_eq!(super::cache_writable(&d.join("home/.cache/lake")), root);
        let _ = std::fs::set_permissions(d.join("home"), std::fs::Permissions::from_mode(0o755));
        let _ = std::fs::remove_dir_all(&d);
    }
}
