//! Where the workspace's crates are.

use std::path::{Path, PathBuf};

/// The directories holding workspace crates: `crates/` before the Dec 2026 consolidation,
/// `engines/` and `ports/` after it (whichever exist), relative to the repository root.
pub const CRATE_ROOTS: [&str; 3] = ["crates", "engines", "ports"];

/// The existing crate root directories under `root`.
pub fn crate_roots(root: &Path) -> Vec<PathBuf> {
    CRATE_ROOTS
        .iter()
        .map(|d| root.join(d))
        .filter(|p| p.is_dir())
        .collect()
}

/// Every entry of the crate root directories, as `std::fs::read_dir` gives them (so callers keep
/// their `flatten()` or `?`); an error only when no crate root exists.
pub fn read_crate_dirs(
    root: &Path,
) -> std::io::Result<std::vec::IntoIter<std::io::Result<std::fs::DirEntry>>> {
    let roots = crate_roots(root);
    if roots.is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            format!("{}: no crates/, engines/ or ports/", root.display()),
        ));
    }
    let mut out = vec![];
    for r in roots {
        out.extend(std::fs::read_dir(r)?);
    }
    Ok(out.into_iter())
}

/// The directory of the workspace crate `name` (`crates/x`, `engines/x` or `ports/x`; `crates/x`
/// when none exists).
pub fn crate_dir(root: &Path, name: impl AsRef<Path>) -> PathBuf {
    let name = name.as_ref();
    for r in crate_roots(root) {
        let d = r.join(name);
        if d.exists() {
            return d;
        }
    }
    root.join("crates").join(name)
}

/// A repository path with its crate root (`crates/`, `engines/` or `ports/`) taken off.
pub fn strip_crate_root(p: &str) -> Option<&str> {
    CRATE_ROOTS
        .iter()
        .find_map(|r| p.strip_prefix(r).and_then(|x| x.strip_prefix('/')))
}
