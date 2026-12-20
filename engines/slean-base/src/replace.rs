//! A file written whole under its name: through a file of its own beside it, renamed into place.

use std::path::Path;

/// `bytes` written as the file at `path` (its directory created when missing) through a file
/// beside it renamed into place: a reader meanwhile reads the old file or the new one whole. Each
/// write has a name of its own (the process and a count), so that several threads (the modules a
/// build runs at once) or processes may write the same file at once, the last rename winning; with
/// one name per process, one thread's rename took the file another was about to rename (spec 015
/// FR21: "writing the native imports: No such file or directory").
pub fn replace_file(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    static WRITES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
        std::fs::create_dir_all(dir)?;
    }
    let n = WRITES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut part = path.as_os_str().to_owned();
    part.push(format!(".{}.{n}.part", std::process::id()));
    std::fs::write(&part, bytes)?;
    std::fs::rename(&part, path).inspect_err(|_| {
        let _ = std::fs::remove_file(&part);
    })
}

#[cfg(test)]
mod tests {
    /// spec 015 FR21: many threads replacing one file at once each succeed, and the file is one of
    /// their writes, whole; its directory is made when missing, and no write is left beside it.
    #[test]
    fn a_file_replaced_from_many_threads_at_once_is_one_write_whole() {
        let d = std::env::temp_dir().join(format!("slean-replace-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let file = d.join("sub/f");
        let writes: Vec<Vec<u8>> = (0..32u8).map(|i| vec![i; 4096 + usize::from(i)]).collect();
        std::thread::scope(|s| {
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
        let _ = std::fs::remove_dir_all(&d);
    }
}
