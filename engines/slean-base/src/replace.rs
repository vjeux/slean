//! A file written whole under its name: through a file of its own beside it, renamed into place.

use std::ffi::OsString;
use std::path::{Path, PathBuf};

/// A name beside `path` for one write of it, to be renamed into place. Each write has its own (the process
/// and a count), so that several threads (the modules a build runs at once) or processes may write the same
/// file at once, the last rename winning; with one name per process, one thread's rename took the file
/// another was about to rename (spec 015 FR21: "writing the native imports: No such file or directory";
/// spec 017 FR69: "failed to write E.c"). It fits wherever the file's own name does (spec 031 FR131).
pub fn beside(path: &Path) -> PathBuf {
    static WRITES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = WRITES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut part = start(path);
    part.push(format!(".{}.{n}.part", std::process::id()));
    path.with_file_name(part)
}

/// The most bytes of a file's name that [`beside`] keeps: a name on disk may have 255, and what it adds has 36
/// at most.
const KEPT: usize = 255 - 36;

/// How the names that [`beside`] gives for `path` start: the file's name, cut when it is a long one.
fn start(path: &Path) -> OsString {
    let name = path.file_name().unwrap_or_default();
    if name.len() <= KEPT {
        return name.to_owned();
    }
    let name = name.to_string_lossy();
    name[..name.floor_char_boundary(KEPT)].to_owned().into()
}

/// Whether [`beside`] gave the name `name` for `path`, in this process or another: a write that ended before
/// its rename leaves such a file. Of a long name, whose start another file may have too, it isn't said.
pub fn is_beside(name: &str, path: &Path) -> bool {
    let own = path.file_name().and_then(|n| n.to_str());
    let rest = own.filter(|n| n.len() <= KEPT);
    rest.and_then(|n| name.strip_prefix(n))
        .is_some_and(|rest| rest.starts_with('.') && rest.ends_with(".part"))
}

/// `bytes` written as the file at `path`: [`replace_with`].
pub fn replace_file(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    replace_with(path, |part| std::fs::write(part, bytes))
}

/// The file `write` makes under the name it is given, put at `path` (its directory created when
/// missing): made [`beside`] it and renamed into place, so that a reader meanwhile reads the old file or
/// the new one whole.
pub fn replace_with(
    path: &Path,
    write: impl FnOnce(&Path) -> std::io::Result<()>,
) -> std::io::Result<()> {
    if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
        std::fs::create_dir_all(dir)?;
    }
    let part = &beside(path);
    write(part)
        .and_then(|()| std::fs::rename(part, path))
        .inspect_err(|_| {
            let _ = std::fs::remove_file(part);
        })
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    /// spec 031 FR131: a file whose name is as long as a disk takes is replaced, one with letters of several
    /// bytes too, and each write's name is its own; a write left behind is known by its name, a long one's not.
    #[test]
    fn a_file_with_the_longest_name_is_replaced() {
        let d = std::env::temp_dir().join(format!("slean-long-name-{}", std::process::id()));
        for name in [
            "a".repeat(255),
            "é".repeat(127),
            "a".repeat(super::KEPT + 1),
        ] {
            let file = d.join(&name);
            super::replace_file(&file, b"one").unwrap();
            super::replace_file(&file, b"two").unwrap();
            assert_eq!(std::fs::read(&file).unwrap(), b"two");
            let (a, b) = (super::beside(&file), super::beside(&file));
            assert_ne!(a, b);
            assert_eq!(a.parent(), file.parent());
            for part in [a, b] {
                let part = part.file_name().unwrap().to_str().unwrap();
                assert!(part.len() <= 255, "{} bytes", part.len());
                assert!(!super::is_beside(part, &file));
            }
            assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
            std::fs::remove_dir_all(&d).unwrap();
        }
        let file = Path::new("lib/K.package.slean");
        let part = super::beside(file);
        assert_eq!(part.parent(), file.parent());
        assert!(super::is_beside(
            part.file_name().unwrap().to_str().unwrap(),
            file
        ));
        for other in [
            "K.package.slean",
            "K.package.slean.lock",
            "KK.package.slean.1.0.part",
        ] {
            assert!(!super::is_beside(other, file), "{other}");
        }
    }

    /// spec 015 FR21: many threads replacing one file at once each succeed, and the file is one of
    /// their writes, whole; its directory is made when missing, and no write is left beside it.
    #[test]
    fn a_file_replaced_from_many_threads_at_once_is_one_write_whole() {
        let d = std::env::temp_dir().join(format!("slean-replace-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let file = d.join("sub/f");
        let writes: Vec<Vec<u8>> = (0..32u8).map(|i| vec![i; 4096 + usize::from(i)]).collect();
        crate::sync::scope(|s| {
            for w in &writes {
                let file = &file;
                s.spawn(move || {
                    for _ in 0..16 {
                        super::replace_file(file, w).expect("replaced");
                    }
                });
            }
        });
        let got = std::fs::read(&file).unwrap();
        assert!(writes.contains(&got), "one write, whole");
        let left: Vec<_> = std::fs::read_dir(d.join("sub"))
            .unwrap()
            .flatten()
            .collect();
        assert_eq!(left.len(), 1, "no write left beside it");
        // A write that fails leaves nothing beside the file, which stays as it was.
        let failed = super::replace_with(&file, |part| {
            std::fs::write(part, b"half")?;
            Err(std::io::Error::other("no more"))
        });
        assert_eq!(failed.unwrap_err().to_string(), "no more");
        assert_eq!(std::fs::read(&file).unwrap(), got);
        assert_eq!(std::fs::read_dir(d.join("sub")).unwrap().count(), 1);
        let _ = std::fs::remove_dir_all(&d);
    }
}
