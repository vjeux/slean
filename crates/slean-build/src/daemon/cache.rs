//! What the daemon keeps between requests (spec 030 FR15-FR17).
//!
//! - [`Stamps`]: the identity (size, modification time, inode, device) of every module file a
//!   check read. The server keeps them for the whole process and restarts the daemon when one
//!   changed: a rebuilt import invalidates not only the snapshots built on it but also the
//!   process's own state (the module's initializers ran once per process, native code was loaded
//!   for it), so a fresh process serves the next check.
//! - [`Cache`]: each file's last snapshot, keyed by the file, its module name and its options. A
//!   new file can start from another file's snapshot with the same header (its imports, reused
//!   by Lean when the header text is the same). The snapshots themselves are the engine's (Lean
//!   objects); the cache only orders them.

use rayon::prelude::*;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

/// A file's identity for staleness checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stamp {
    pub len: u64,
    pub mtime: i64,
    pub mtime_nsec: i64,
    pub ino: u64,
    pub dev: u64,
}

impl Stamp {
    pub fn of(path: &Path) -> Option<Stamp> {
        let m = std::fs::metadata(path).ok()?;
        Some(Stamp {
            len: m.len(),
            mtime: m.mtime(),
            mtime_nsec: m.mtime_nsec(),
            ino: m.ino(),
            dev: m.dev(),
        })
    }

    fn mtime_ns(&self) -> i128 {
        i128::from(self.mtime) * 1_000_000_000 + i128::from(self.mtime_nsec)
    }
}

/// The stamps of a set of files (sorted by path; a missing file is stamped as missing).
#[derive(Clone, Debug, Default)]
pub struct Stamps {
    files: Vec<(PathBuf, Option<Stamp>)>,
}

fn unix_ns(t: std::time::SystemTime) -> i128 {
    t.duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos() as i128)
}

impl Stamps {
    /// Stamps `paths` (in parallel).
    pub fn capture(paths: Vec<PathBuf>) -> Stamps {
        let mut s = Stamps::default();
        s.add(paths);
        s
    }

    /// Adds the stamps of the files of `paths` not stamped yet; returns whether a newly stamped
    /// file is missing or was modified between `from` and `to` (the run that read it: it may have
    /// changed while it was read, so its stamp, taken after, may not be what was read). A
    /// modification time in the future is a skewed clock, not a write.
    pub fn add_checked(
        &mut self,
        paths: Vec<PathBuf>,
        from: std::time::SystemTime,
        to: std::time::SystemTime,
    ) -> bool {
        let (from, to) = (unix_ns(from), unix_ns(to));
        self.add(paths).iter().any(|s| match s {
            None => true,
            Some(s) => from <= s.mtime_ns() && s.mtime_ns() <= to,
        })
    }

    /// Adds the stamps of the files of `paths` not stamped yet; returns the new stamps.
    fn add(&mut self, paths: Vec<PathBuf>) -> Vec<Option<Stamp>> {
        let mut paths = paths;
        paths.par_sort_unstable();
        paths.dedup();
        paths.retain(|p| {
            self.files
                .binary_search_by(|(q, _)| q.as_path().cmp(p))
                .is_err()
        });
        if paths.is_empty() {
            return Vec::new();
        }
        let new: Vec<(PathBuf, Option<Stamp>)> = paths
            .into_par_iter()
            .map(|p| {
                let s = Stamp::of(&p);
                (p, s)
            })
            .collect();
        let stamps = new.iter().map(|(_, s)| *s).collect();
        self.files.extend(new);
        self.files.par_sort_unstable_by(|a, b| a.0.cmp(&b.0));
        stamps
    }

    /// A file whose stamp changed since it was taken, if any (checked in parallel).
    pub fn changed(&self) -> Option<PathBuf> {
        self.files
            .par_iter()
            .find_any(|(p, s)| Stamp::of(p) != *s)
            .map(|(p, _)| p.clone())
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}

/// What a snapshot was made from: the file (canonical path), its module name and its options.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FileKey {
    pub file: PathBuf,
    pub module: String,
    pub options: String,
}

/// What a file's imports were processed from: its header (imports and module flag, as Lake's
/// header parser reads them) and its options.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HeaderKey {
    pub header: String,
    pub options: String,
}

impl HeaderKey {
    /// The header key of a file with text `text` and options `options`, when its header parses.
    pub fn of(text: &str, options: &str) -> Option<HeaderKey> {
        let h = crate::lake::header::parse_header(text).ok()?;
        let mut s = format!("module={}", h.is_module);
        for i in &h.imports {
            s.push_str(&format!(
                ";{}:{}{}{}",
                i.module,
                u8::from(i.import_all),
                u8::from(i.is_exported),
                u8::from(i.is_meta)
            ));
        }
        Some(HeaderKey {
            header: s,
            options: options.to_string(),
        })
    }

    /// The part of a daemon's socket name for the imports (spec 030 FR14): empty for a file that
    /// imports nothing but the prelude (`Init`, the binary and environment's first daemon), else 16
    /// hex digits of a digest of the header (options do not change which modules are imported).
    pub fn socket_part(&self) -> String {
        let prelude_only = self
            .header
            .split(';')
            .skip(1)
            .all(|i| i.starts_with("Init:"));
        if prelude_only {
            return String::new();
        }
        blake3::hash(self.header.as_bytes()).to_hex()[..16].to_string()
    }
}

/// One kept snapshot.
pub struct Entry<T> {
    pub key: FileKey,
    pub header: Option<HeaderKey>,
    pub value: T,
    last_used: u64,
}

/// The kept snapshots, the least recently used dropped beyond a capacity.
pub struct Cache<T> {
    entries: Vec<Entry<T>>,
    capacity: usize,
    tick: u64,
}

/// Where a request's starting snapshot comes from.
pub enum Start<'a, T> {
    /// The file's own last snapshot (Lean reuses it up to the first edit), taken out of the
    /// cache.
    Same(Entry<T>),
    /// Another file's snapshot with the same header (Lean reuses its imports).
    Header(&'a Entry<T>),
    /// Nothing usable: process from scratch.
    Fresh,
}

impl<T> Cache<T> {
    /// A cache keeping at most `capacity` snapshots.
    pub fn new(capacity: usize) -> Cache<T> {
        Cache {
            entries: Vec::new(),
            capacity: capacity.max(1),
            tick: 0,
        }
    }

    /// `SLEAN_DAEMON_FILES`, default 8.
    pub fn capacity_from_env() -> usize {
        std::env::var("SLEAN_DAEMON_FILES")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(8)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The snapshot to start `key` from.
    pub fn start(&mut self, key: &FileKey, header: Option<&HeaderKey>) -> Start<'_, T> {
        self.tick += 1;
        if let Some(i) = self.entries.iter().position(|e| &e.key == key) {
            return Start::Same(self.entries.swap_remove(i));
        }
        let Some(header) = header else {
            return Start::Fresh;
        };
        match self
            .entries
            .iter_mut()
            .filter(|e| e.header.as_ref() == Some(header))
            .max_by_key(|e| e.last_used)
        {
            Some(e) => {
                e.last_used = self.tick;
                Start::Header(e)
            }
            None => Start::Fresh,
        }
    }

    /// Keeps a snapshot; returns the snapshots dropped to stay within the capacity (to be freed
    /// after the reply).
    pub fn insert(&mut self, key: FileKey, header: Option<HeaderKey>, value: T) -> Vec<T> {
        self.tick += 1;
        let mut dropped = Vec::new();
        if let Some(i) = self.entries.iter().position(|e| e.key == key) {
            dropped.push(self.entries.swap_remove(i).value);
        }
        self.entries.push(Entry {
            key,
            header,
            value,
            last_used: self.tick,
        });
        while self.entries.len() > self.capacity {
            let (i, _) = self
                .entries
                .iter()
                .enumerate()
                .min_by_key(|(_, e)| e.last_used)
                .expect("over capacity, so not empty");
            dropped.push(self.entries.swap_remove(i).value);
        }
        dropped
    }

    /// The kept snapshots, most recently used first: (file, module).
    /// The value kept for `key`, to update in place.
    pub fn get_mut(&mut self, key: &FileKey) -> Option<&mut T> {
        self.entries
            .iter_mut()
            .find(|e| &e.key == key)
            .map(|e| &mut e.value)
    }

    /// The kept values, in no particular order.
    pub fn values(&self) -> impl Iterator<Item = &T> {
        self.entries.iter().map(|e| &e.value)
    }

    pub fn summary(&self) -> Vec<(String, String)> {
        let mut v: Vec<&Entry<T>> = self.entries.iter().collect();
        v.sort_by_key(|e| std::cmp::Reverse(e.last_used));
        v.iter()
            .map(|e| (e.key.file.display().to_string(), e.key.module.clone()))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tmp(name: &str) -> PathBuf {
        let d =
            std::env::temp_dir().join(format!("slean-daemon-cache-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn key(file: &str) -> FileKey {
        FileKey {
            file: PathBuf::from(file),
            module: file.trim_end_matches(".lean").into(),
            options: String::new(),
        }
    }

    /// spec 030 FR15: a module file that was rewritten, replaced or removed is detected; files
    /// written while the check that read them ran are reported.
    #[test]
    fn changed_module_files_are_detected() {
        let d = tmp("stamps");
        let a = d.join("A.olean");
        let b = d.join("B.olean");
        std::fs::write(&a, b"one").unwrap();
        std::fs::write(&b, b"two").unwrap();
        let before = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
        let mut s = Stamps::default();
        assert!(!s.add_checked(vec![a.clone()], before, before));
        // Merging stamps only what is new.
        assert!(!s.add_checked(vec![a.clone(), b.clone(), b.clone()], before, before));
        assert_eq!(s.len(), 2);
        assert!(s.changed().is_none());
        // A rebuilt module: same size, new contents through a new inode (written and renamed,
        // as Lean writes `.olean` files).
        let t = d.join("A.olean.tmp");
        std::fs::write(&t, b"uno").unwrap();
        std::fs::rename(&t, &a).unwrap();
        assert_eq!(s.changed(), Some(a.clone()));
        let s = Stamps::capture(vec![b.clone()]);
        std::fs::remove_file(&b).unwrap();
        assert_eq!(s.changed(), Some(b.clone()));
        // A file written during the run that read it.
        let c = d.join("C.olean");
        let from = std::time::SystemTime::now() - std::time::Duration::from_secs(1);
        std::fs::write(&c, b"three").unwrap();
        let to = std::time::SystemTime::now() + std::time::Duration::from_secs(1);
        assert!(Stamps::default().add_checked(vec![c.clone()], from, to));
        assert!(Stamps::default().add_checked(vec![d.join("missing")], from, to));
        // Files already stamped are not stamped again.
        let mut s = Stamps::capture(vec![c.clone()]);
        assert!(!s.add_checked(vec![c.clone()], from, to));
    }

    /// spec 030 FR16: a file starts from its own snapshot; a new file from the most recent
    /// snapshot with the same header and options; other headers and options don't count.
    #[test]
    fn new_files_start_from_a_snapshot_with_the_same_header() {
        let mut c: Cache<&str> = Cache::new(8);
        let mathlib = HeaderKey::of("import Mathlib\n\ntheorem x : True := trivial\n", "").unwrap();
        // The header key reads imports, not the text after them.
        assert_eq!(
            Some(mathlib.clone()),
            HeaderKey::of("import Mathlib\n#check 1\n", "")
        );
        assert_ne!(
            Some(mathlib.clone()),
            HeaderKey::of("import Mathlib\n", "pp.all=true")
        );
        assert_ne!(
            Some(mathlib.clone()),
            HeaderKey::of("module\nimport Mathlib\n", "")
        );
        assert_ne!(Some(mathlib.clone()), HeaderKey::of("import Lean\n", ""));
        // spec 030 FR14: the prelude's files share the first daemon; other imports name theirs.
        assert_eq!(
            HeaderKey::of("theorem x : True := trivial\n", "")
                .unwrap()
                .socket_part(),
            ""
        );
        assert_eq!(
            HeaderKey::of("module\n", "-Dx=1\0").unwrap().socket_part(),
            ""
        );
        assert_eq!(mathlib.socket_part().len(), 16);
        assert_eq!(
            HeaderKey::of("import Mathlib\n", "pp.all=true")
                .unwrap()
                .socket_part(),
            mathlib.socket_part()
        );
        assert_ne!(
            HeaderKey::of("import Lean\n", "").unwrap().socket_part(),
            mathlib.socket_part()
        );
        c.insert(key("A.lean"), Some(mathlib.clone()), "A");
        c.insert(key("B.lean"), Some(mathlib.clone()), "B");
        let lean = HeaderKey::of("import Lean\n", "").unwrap();
        c.insert(key("C.lean"), Some(lean.clone()), "C");
        match c.start(&key("A.lean"), Some(&mathlib)) {
            Start::Same(e) => {
                assert_eq!(e.value, "A");
                c.insert(e.key, e.header, "A2");
            }
            _ => panic!("A's own snapshot"),
        }
        match c.start(&key("D.lean"), Some(&mathlib)) {
            Start::Header(e) => assert_eq!(e.value, "A2"),
            _ => panic!("A has the same header and was used last"),
        }
        let other = HeaderKey::of("import Std\n", "").unwrap();
        assert!(matches!(
            c.start(&key("D.lean"), Some(&other)),
            Start::Fresh
        ));
        assert!(matches!(c.start(&key("D.lean"), None), Start::Fresh));
        assert_eq!(c.len(), 3);
    }

    /// spec 030 FR17: at most the capacity is kept, the least recently used dropped first; a
    /// file's new snapshot replaces its old one.
    #[test]
    fn the_cache_keeps_the_most_recently_used() {
        let mut c: Cache<&str> = Cache::new(2);
        assert!(c.insert(key("A.lean"), None, "A1").is_empty());
        assert!(c.insert(key("B.lean"), None, "B1").is_empty());
        assert_eq!(c.insert(key("A.lean"), None, "A2"), vec!["A1"]);
        // B is now the least recently used.
        assert_eq!(c.insert(key("C.lean"), None, "C1"), vec!["B1"]);
        let files: Vec<String> = c.summary().into_iter().map(|(f, _)| f).collect();
        assert_eq!(files, vec!["C.lean", "A.lean"]);
    }
}
