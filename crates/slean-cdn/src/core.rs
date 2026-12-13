//! A toolchain's Lean core as a store (spec 035 FR8): the release carries `lib/lean`'s module
//! files (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`) as one value-store
//! database, `lib/lean/slean-core.slean`, and the first run writes them back into `lib/lean`,
//! byte-identical to the files the store was made from (spec 018 FR13).

use std::path::{Path, PathBuf};

/// The store's file name in `lib/lean`.
pub const STORE: &str = "slean-core.slean";

/// The marker a hydrated `lib/lean` holds, written once every file is in place.
pub const MARKER: &str = ".slean-core-hydrated";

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
    let store = lib_lean.join(STORE);
    let db = slean_db::Db::open(&store).map_err(|e| format!("{}: {e}", store.display()))?;
    let enc = slean_db::values::of_db(&db)
        .map_err(|e| format!("{}: {e}", store.display()))?
        .ok_or_else(|| format!("{}: no value store", store.display()))?;
    let dec = slean_db::values::decode(&enc).map_err(|e| format!("{}: {e}", store.display()))?;
    drop(enc);
    let parent = lib_lean.parent().unwrap_or(Path::new("."));
    let tmp = parent.join(format!(".slean-core.tmp.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let r = dec
        .hydrate(&tmp)
        .map_err(|e| format!("{}: {e}", tmp.display()))
        .and_then(|_| move_tree(&tmp, lib_lean));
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

/// Hydrates the running toolchain's Lean core if it has to be (FR8), reporting a failure on
/// standard error once: run at the start of every tool, it costs one `stat` once hydrated.
pub fn ensure_own() {
    let Some(lib) = own_lib_lean() else {
        return;
    };
    if !pending(&lib) {
        return;
    }
    if let Err(e) = hydrate(&lib) {
        eprintln!(
            "slean: could not write the toolchain's Lean core into {}: {e}",
            lib.display()
        );
    }
}
