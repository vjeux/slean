//! Fetching corpus sources: git repositories at pinned revisions, and directory copies.

use crate::process::{self, Spec};
use std::path::Path;

/// Makes `dest` a checkout of `url` at commit `rev` (fetched alone, without history), unless
/// it already is one. The commit is recorded in `dest/.oracle-rev`.
pub fn git_checkout(url: &str, rev: &str, dest: &Path, logs: &Path) -> Result<(), String> {
    let marker = dest.join(".oracle-rev");
    if std::fs::read_to_string(&marker).is_ok_and(|s| s.trim() == rev) {
        return Ok(());
    }
    eprintln!("oracle: fetching {url} at {rev}");
    if dest.exists() {
        std::fs::remove_dir_all(dest).map_err(|e| format!("{}: {e}", dest.display()))?;
    }
    std::fs::create_dir_all(dest).map_err(|e| format!("{}: {e}", dest.display()))?;
    std::fs::create_dir_all(logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let log = logs.join(format!(
        "git-{}.log",
        dest.file_name().unwrap().to_string_lossy()
    ));
    for args in [
        vec!["init", "--quiet"],
        vec!["remote", "add", "origin", url],
        vec!["fetch", "--quiet", "--depth", "1", "origin", rev],
        vec!["checkout", "--quiet", "FETCH_HEAD"],
    ] {
        process::run_checked(&Spec::new("git", dest).args(&args), &log, "git")?;
    }
    std::fs::write(&marker, rev).map_err(|e| format!("{}: {e}", marker.display()))?;
    Ok(())
}

/// Copies the directory tree `src` to `dest` (which must not exist), symbolic links as
/// links, skipping entries named in `skip`.
pub fn copy_tree(src: &Path, dest: &Path, skip: &[&str]) -> Result<(), String> {
    std::fs::create_dir_all(dest).map_err(|e| format!("{}: {e}", dest.display()))?;
    let entries = std::fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))?;
    for e in entries {
        let e = e.map_err(|e| e.to_string())?;
        let name = e.file_name();
        if skip.iter().any(|s| name == *s) {
            continue;
        }
        let from = e.path();
        let to = dest.join(&name);
        let ft = e.file_type().map_err(|e| e.to_string())?;
        if ft.is_symlink() {
            let target = std::fs::read_link(&from).map_err(|e| e.to_string())?;
            std::os::unix::fs::symlink(&target, &to)
                .map_err(|e| format!("{}: {e}", to.display()))?;
        } else if ft.is_dir() {
            copy_tree(&from, &to, skip)?;
        } else {
            std::fs::copy(&from, &to).map_err(|e| format!("{}: {e}", to.display()))?;
        }
    }
    Ok(())
}

/// Removes a directory tree if it exists.
pub fn remove_tree(p: &Path) -> Result<(), String> {
    if p.symlink_metadata().is_ok() {
        if p.is_dir() && !p.symlink_metadata().unwrap().file_type().is_symlink() {
            std::fs::remove_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
        } else {
            std::fs::remove_file(p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    Ok(())
}

/// Every file under `dir` (relative to `base`), sorted, skipping directories named in
/// `skip`.
pub fn files_under(
    base: &Path,
    dir: &Path,
    skip: &[&str],
    out: &mut Vec<std::path::PathBuf>,
) -> Result<(), String> {
    let mut entries: Vec<_> = std::fs::read_dir(base.join(dir))
        .map_err(|e| format!("{}: {e}", base.join(dir).display()))?
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let name = e.file_name();
        if skip.iter().any(|s| name == *s) {
            continue;
        }
        let rel = dir.join(&name);
        let ft = e.file_type().map_err(|e| e.to_string())?;
        if ft.is_dir() {
            files_under(base, &rel, skip, out)?;
        } else {
            out.push(rel);
        }
    }
    Ok(())
}
