//! Fetching corpus sources: git repositories at pinned revisions, and directory copies.

use crate::process::{self, Spec};
use std::path::Path;

/// Where a checkout at `dest` says which commit it's of.
fn marker(dest: &Path) -> std::path::PathBuf {
    dest.join(".oracle-rev")
}

/// Whether `dest` is a checkout at commit `rev` ([`git_checkout`]).
pub fn is_at(dest: &Path, rev: &str) -> bool {
    std::fs::read_to_string(marker(dest)).is_ok_and(|s| s.trim() == rev)
}

/// Where a project that the reference's Lake built, at `dir`, says so, once it's whole.
pub fn built_marker(dir: &Path) -> std::path::PathBuf {
    dir.join(".oracle-built")
}

/// Whether the reference's Lake has built the project at `dir`, all of it.
pub fn is_built(dir: &Path) -> bool {
    built_marker(dir).is_file()
}

/// Makes `dest` a checkout of `url` at commit `rev` (fetched alone, without history), unless
/// it already is one. The commit is recorded in `dest/.oracle-rev`.
pub fn git_checkout(url: &str, rev: &str, dest: &Path, logs: &Path) -> Result<(), String> {
    let marker = marker(dest);
    if is_at(dest, rev) {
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

/// Creates a symbolic link `dst -> src` on Unix, or a Windows file/directory link (falling back
/// to a copy when unprivileged Windows rejects symlinks).
pub fn symlink_any(src: &Path, dst: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(src, dst)
    }
    #[cfg(windows)]
    {
        let resolved = if src.is_absolute() {
            src.to_path_buf()
        } else {
            dst.parent()
                .map(|p| p.join(src))
                .unwrap_or_else(|| src.to_path_buf())
        };
        let is_dir = resolved.is_dir();
        let res = if is_dir {
            std::os::windows::fs::symlink_dir(src, dst)
        } else {
            std::os::windows::fs::symlink_file(src, dst)
        };
        if res.is_ok() {
            return Ok(());
        }
        if is_dir {
            let mut cmd = std::process::Command::new("cmd");
            cmd.args(["/C", "mklink", "/J"]);
            cmd.arg(dst).arg(&resolved);
            if cmd.output().is_ok_and(|o| o.status.success()) {
                return Ok(());
            }
            return copy_tree(&resolved, dst, &[]).map_err(std::io::Error::other);
        }
        std::fs::hard_link(&resolved, dst).or_else(|_| std::fs::copy(&resolved, dst).map(|_| ()))
    }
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
            symlink_any(&target, &to).map_err(|e| format!("{}: {e}", to.display()))?;
        } else if ft.is_dir() {
            copy_tree(&from, &to, skip)?;
        } else {
            std::fs::copy(&from, &to).map_err(|e| format!("{}: {e}", to.display()))?;
        }
    }
    Ok(())
}

/// spec 040 FR53: `src`'s tree made again at `dest` with hard links to its files (copies where a
/// hard link cannot be made, as across file systems), its directories real and its symbolic links
/// the same links: a test that copies the tree gets files, not links out of its copy.
pub fn link_tree(src: &Path, dest: &Path) -> Result<(), String> {
    std::fs::create_dir_all(dest).map_err(|e| format!("{}: {e}", dest.display()))?;
    for e in std::fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (from, to) = (e.path(), dest.join(e.file_name()));
        let ft = e.file_type().map_err(|e| e.to_string())?;
        if ft.is_symlink() {
            let target = std::fs::read_link(&from).map_err(|e| e.to_string())?;
            symlink_any(&target, &to).map_err(|e| format!("{}: {e}", to.display()))?;
        } else if ft.is_dir() {
            link_tree(&from, &to)?;
        } else if std::fs::hard_link(&from, &to).is_err() {
            std::fs::copy(&from, &to).map_err(|e| format!("{}: {e}", to.display()))?;
        }
    }
    Ok(())
}

/// Lets the owner of the directories in the tree at `p` read and change them, as far as they're the user's.
fn open_directories(p: &Path) {
    let Ok(is) = p.symlink_metadata() else { return };
    if !is.is_dir() {
        return;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mode = is.permissions().mode() | 0o700;
        let _ = std::fs::set_permissions(p, std::fs::Permissions::from_mode(mode));
    }
    for e in std::fs::read_dir(p).into_iter().flatten().flatten() {
        open_directories(&e.path());
    }
}

/// Removes a directory tree if it exists: again for a second where a program that is about to end still wrote
/// a file there.
pub fn remove_tree(p: &Path) -> Result<(), String> {
    if p.symlink_metadata().is_ok() {
        if p.is_dir() && !p.symlink_metadata().unwrap().file_type().is_symlink() {
            let mut left = 10;
            while let Err(e) = std::fs::remove_dir_all(p) {
                match e.kind() {
                    _ if left == 0 => return Err(format!("{}: {e}", p.display())),
                    // (a test that was stopped leaves a directory that nobody may read)
                    std::io::ErrorKind::PermissionDenied => open_directories(p),
                    std::io::ErrorKind::DirectoryNotEmpty => {
                        std::thread::sleep(std::time::Duration::from_millis(100));
                    }
                    _ => return Err(format!("{}: {e}", p.display())),
                }
                left -= 1;
            }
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

// hard links' inodes and symbolic links (Unix)
#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::MetadataExt;

    /// spec 040 FR92: a test's directory goes, too, where a run that was stopped left one in it that nobody may read; what a link in it leads
    /// to stays as it is.
    #[cfg(unix)]
    #[test]
    fn a_closed_directory_is_removed() {
        use std::os::unix::fs::PermissionsExt as _;
        let root = std::env::temp_dir().join(format!("slean-closed-dir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (closed, outside) = (root.join("test/a/closed"), root.join("outside"));
        std::fs::create_dir_all(closed.join("in")).unwrap();
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::write(closed.join("in/file"), "x").unwrap();
        std::os::unix::fs::symlink(&outside, root.join("test/link")).unwrap();
        let mode = |p: &Path, mode| {
            std::fs::set_permissions(p, std::fs::Permissions::from_mode(mode)).unwrap();
        };
        mode(&closed.join("in"), 0o500);
        mode(&closed, 0);
        mode(&outside, 0o500);
        remove_tree(&root.join("test")).unwrap();
        assert!(!root.join("test").exists());
        assert_eq!(outside.metadata().unwrap().mode() & 0o777, 0o500);
        mode(&outside, 0o700);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 040 FR53: a tree made again of hard links holds real directories and the same files
    /// (one inode each), and its relative links still point inside it, so that a copy of it is
    /// self-contained (Lean's tests/pkg/lean-beam copies `lib/lean-beam`). Positive control: a
    /// symbolic link to the source directory, which `cp -R` copies as the link itself, is not.
    #[test]
    fn a_linked_tree_holds_files_not_links_out() {
        let root = std::env::temp_dir().join(format!("slean-link-tree-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let src = root.join("src");
        std::fs::create_dir_all(src.join("sub")).unwrap();
        std::fs::write(src.join("lib.so"), b"elf").unwrap();
        std::fs::write(src.join("sub").join("data"), b"x").unwrap();
        std::os::unix::fs::symlink("lib.so", src.join("lib.so.1")).unwrap();
        let dest = root.join("dest");
        link_tree(&src, &dest).unwrap();
        assert!(!dest.symlink_metadata().unwrap().file_type().is_symlink());
        assert!(dest.join("sub").symlink_metadata().unwrap().is_dir());
        assert_eq!(
            std::fs::metadata(src.join("lib.so")).unwrap().ino(),
            std::fs::metadata(dest.join("lib.so")).unwrap().ino()
        );
        assert_eq!(
            std::fs::read_link(dest.join("lib.so.1")).unwrap(),
            Path::new("lib.so")
        );
        assert_eq!(std::fs::read(dest.join("sub").join("data")).unwrap(), b"x");
        let linked = root.join("linked");
        symlink_any(&src, &linked).unwrap();
        assert!(linked.symlink_metadata().unwrap().file_type().is_symlink());
        let _ = std::fs::remove_dir_all(&root);
    }
}
