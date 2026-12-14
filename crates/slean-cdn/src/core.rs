//! A toolchain's Lean core as a store (spec 035 FR8): the release carries `lib/lean`'s module
//! files (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`) as one value-store file
//! (`values::to_file`), `lib/lean/slean-core.slean`, and the first run writes them back into `lib/lean`,
//! byte-identical to the files the store was made from (spec 018 FR13).

use std::path::{Path, PathBuf};

/// The store's file name in `lib/lean`.
pub const STORE: &str = "slean-core.slean";

/// The marker a hydrated `lib/lean` holds, written once every file is in place.
pub const MARKER: &str = ".slean-core-hydrated";

/// The threads a first run hydrates with, at most.
pub const HYDRATE_THREADS: usize = 8;

/// The lock the first runs take beside the store, so that one of them hydrates.
pub const LOCK: &str = ".slean-core.lock";

/// Whether `lib_lean` still has to be hydrated: it holds the store and no marker.
pub fn pending(lib_lean: &Path) -> bool {
    lib_lean.join(STORE).is_file() && !lib_lean.join(MARKER).exists()
}

/// Writes the store's module files into `lib_lean` unless it is hydrated already (FR8): decoded
/// into a directory beside it, moved into place file by file (a file already there is kept),
/// then marked. A run that races another writes the same bytes, so either order is right.
pub fn hydrate(lib_lean: &Path) -> Result<bool, String> {
    if !pending(lib_lean) {
        return Ok(false);
    }
    // The first `lake build` after an install starts many tools at once: one decodes, the others
    // wait on the lock and then find the marker (perf-daemon).
    let lock_path = lib_lean.join(LOCK);
    let lock = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&lock_path)
        .map_err(|e| format!("{}: {e}", lock_path.display()))?;
    lock.lock()
        .map_err(|e| format!("{}: {e}", lock_path.display()))?;
    if !pending(lib_lean) {
        return Ok(false);
    }
    let store = lib_lean.join(STORE);
    let parent = lib_lean.parent().unwrap_or(Path::new("."));
    let tmp = parent.join(format!(".slean-core.tmp.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    // At most HYDRATE_THREADS threads: most of a wide machine's peak is its threads' own state
    // (olean/db, Dec 13, the core db: 166 threads 5.6 s and 4.87 GB, 8 threads 8.4 s and 2.64 GB).
    let threads = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(HYDRATE_THREADS);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| e.to_string())?;
    let r = pool.install(|| -> Result<(), String> {
        // A store file (`values::to_file`), or a whole database: its value store alone is read.
        let bytes = std::fs::read(&store).map_err(|e| format!("{}: {e}", store.display()))?;
        let enc = slean_db::values::of_file(&bytes)
            .map_err(|e| format!("{}: {e}", store.display()))?
            .ok_or_else(|| format!("{}: no value store", store.display()))?;
        drop(bytes);
        let dec =
            slean_db::values::decode(&enc).map_err(|e| format!("{}: {e}", store.display()))?;
        drop(enc);
        dec.hydrate(&tmp)
            .map_err(|e| format!("{}: {e}", tmp.display()))?;
        move_tree(&tmp, lib_lean)
    });
    let _ = std::fs::remove_dir_all(&tmp);
    r?;
    std::fs::write(lib_lean.join(MARKER), b"")
        .map_err(|e| format!("{}: {e}", lib_lean.display()))?;
    Ok(true)
}

/// Moves every file under `from` to the same place under `to`, keeping a file `to` already has.
fn move_tree(from: &Path, to: &Path) -> Result<(), String> {
    let mut stack: Vec<PathBuf> = vec![PathBuf::new()];
    while let Some(rel) = stack.pop() {
        let dir = from.join(&rel);
        std::fs::create_dir_all(to.join(&rel)).map_err(|e| format!("{}: {e}", to.display()))?;
        for e in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let e = e.map_err(|e| e.to_string())?;
            let r = rel.join(e.file_name());
            if e.file_type().map_err(|e| e.to_string())?.is_dir() {
                stack.push(r);
            } else if !to.join(&r).exists() {
                std::fs::rename(e.path(), to.join(&r))
                    .map_err(|err| format!("{}: {err}", to.join(&r).display()))?;
            }
        }
    }
    Ok(())
}

/// The running toolchain's `lib/lean`: `<exe>/../../lib/lean`, through the links to the
/// multi-call binary (spec 004 FR26).
pub fn own_lib_lean() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?.canonicalize().ok()?;
    Some(exe.parent()?.parent()?.join("lib").join("lean"))
}

/// Hydrates the running toolchain's Lean core if it has to be (FR8): run at the start of every
/// tool, it costs one `stat` once hydrated. It writes nothing to standard output or error unless it
/// fails (the toolchain cannot then find `Init`); what it did goes to `SLEAN_CDN_LOG`.
pub fn ensure_own() {
    let Some(lib) = own_lib_lean() else {
        return;
    };
    if !pending(&lib) {
        return;
    }
    match hydrate(&lib) {
        Ok(true) => crate::log(&format!(
            "slean-cdn: wrote the Lean core into {}",
            lib.display()
        )),
        Ok(false) => {}
        Err(e) => eprintln!(
            "slean: could not write the toolchain's Lean core into {}: {e}",
            lib.display()
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR8: a toolchain with the store and no marker is pending; the first run moves the
    /// hydrated files into `lib/lean`, keeping a file already there; the marker ends it.
    #[test]
    fn the_first_run_moves_the_core_into_place() {
        let d = std::env::temp_dir().join(format!("slean-core-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (lib, hyd) = (d.join("lib/lean"), d.join("hydrated"));
        std::fs::create_dir_all(lib.join("Init")).unwrap();
        std::fs::create_dir_all(hyd.join("Init")).unwrap();
        assert!(!pending(&lib), "no store");
        std::fs::write(lib.join(STORE), b"store").unwrap();
        assert!(pending(&lib));
        std::fs::write(lib.join("Init/Core.ilean"), b"ilean").unwrap();
        std::fs::write(lib.join("Init.olean"), b"kept").unwrap();
        std::fs::write(hyd.join("Init.olean"), b"new").unwrap();
        std::fs::write(hyd.join("Init/Core.olean"), b"core").unwrap();
        move_tree(&hyd, &lib).unwrap();
        assert_eq!(std::fs::read(lib.join("Init.olean")).unwrap(), b"kept");
        assert_eq!(std::fs::read(lib.join("Init/Core.olean")).unwrap(), b"core");
        assert_eq!(
            std::fs::read(lib.join("Init/Core.ilean")).unwrap(),
            b"ilean"
        );
        std::fs::write(lib.join(MARKER), b"").unwrap();
        assert!(!pending(&lib), "marked");
        assert_eq!(
            hydrate(&lib),
            Ok(false),
            "a marked toolchain is not hydrated again"
        );
        let _ = std::fs::remove_dir_all(d);
    }
}

/// spec 038 DEC-2: fills the region cache with the Lean core of a toolchain whose `lib/lean` holds
/// it as `.store.slean` (spec 038 FR2), as the first `lean` to import it would, so that none pays
/// for it: what its installer runs. The number of modules written (0: no such store, or all were
/// cached), or `None` when the region cache is off (`SLEAN_REGION_CACHE=0`).
pub fn fill(lib_lean: &Path) -> Result<Option<usize>, String> {
    let store = lib_lean.join(slean_db::native::STORE_FILE);
    if !store.is_file() {
        return Ok(Some(0));
    }
    if slean_db::native::cache_root().is_none() {
        return Ok(None);
    }
    let dirs = vec![lib_lean.to_path_buf()];
    slean_db::native::fill_cache(&store, &|| dirs.clone())
        .map(Some)
        .map_err(|e| format!("{}: {e} (spec 038 DEC-2)", store.display()))
}
