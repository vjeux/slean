//! spec 007 FR9: how a [`crate::cache::Cache`] stays within what it may be: what wasn't used for longest goes first. What
//! goes or stays as one is an entry: a file and its seal, or a directory as a whole (its bytes summed, its newest
//! modification time its use), so that none is ever left half removed.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// Entries younger than this stay, however much there is: a process may still be writing them, or about to put them in
/// place.
pub(crate) const YOUNG: Duration = Duration::from_secs(600);

/// One entry of a cache.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Entry {
    pub(crate) path: PathBuf,
    /// Whether its seal is beside it ([`crate::seal_path`]).
    sealed: bool,
    pub(crate) bytes: u64,
    /// The newest modification time in it.
    used: SystemTime,
}

/// The bytes and the newest modification time of `p`, a file or a directory (whose files are
/// summed, symbolic links not followed).
fn measure(p: &Path) -> (u64, SystemTime) {
    let Ok(m) = std::fs::symlink_metadata(p) else {
        return (0, SystemTime::UNIX_EPOCH);
    };
    let mtime = crate::file::written(&m).unwrap_or(SystemTime::UNIX_EPOCH);
    if !m.is_dir() {
        return (m.len(), mtime);
    }
    let (mut bytes, mut used) = (0, mtime);
    if let Ok(rd) = std::fs::read_dir(p) {
        for e in rd.flatten() {
            let (b, u) = measure(&e.path());
            bytes += b;
            used = used.max(u);
        }
    }
    (bytes, used)
}

/// The bytes `p` holds: a file's, or a directory's files summed.
pub(crate) fn size(p: &Path) -> u64 {
    measure(p).0
}

/// What's in `dir`: nothing when it isn't there.
pub(crate) fn listed(dir: &Path) -> Vec<PathBuf> {
    let all = std::fs::read_dir(dir).into_iter().flatten().flatten();
    all.map(|e| e.path()).collect()
}

/// `paths` as entries, the least recently used first.
pub(crate) fn entries(paths: Vec<PathBuf>) -> Vec<Entry> {
    let there: HashSet<&PathBuf> = paths.iter().collect();
    let seals: HashSet<PathBuf> = paths.iter().map(|p| crate::seal_path(p)).collect();
    let entry = |path: &PathBuf| {
        let (mut bytes, mut used) = measure(path);
        let seal = crate::seal_path(path);
        let sealed = there.contains(&seal);
        if sealed {
            let (b, u) = measure(&seal);
            (bytes, used) = (bytes + b, used.max(u));
        }
        Entry {
            path: path.clone(),
            sealed,
            bytes,
            used,
        }
    };
    // (the seal of a file that is there goes with that)
    let of = |path: &&PathBuf| !seals.contains(*path);
    let mut out: Vec<Entry> = paths.iter().filter(of).map(entry).collect();
    out.sort_by(|a, b| a.used.cmp(&b.used).then_with(|| a.path.cmp(&b.path)));
    out
}

/// Removes `path`, a file, a directory with all that's in it, or a link and not what it leads to.
pub(crate) fn remove(path: &Path) -> std::io::Result<()> {
    match std::fs::symlink_metadata(path)?.is_dir() {
        true => std::fs::remove_dir_all(path),
        false => std::fs::remove_file(path),
    }
}

/// Which of `entries` (the least recently used first) go, so that what's left holds at most nine tenths of `most`: the
/// oldest, but none used after `young_after`, none that `keep` names, and none that's empty: nothing is won by it, and it may
/// be the lock that somebody holds. Nothing while all of them hold no more than `most`.
fn over<'a>(
    entries: &'a [Entry],
    most: u64,
    young_after: SystemTime,
    keep: &[&Path],
) -> Vec<&'a Entry> {
    let total: u64 = entries.iter().map(|e| e.bytes).sum();
    if total <= most {
        return Vec::new();
    }
    let target = most / 10 * 9;
    let mut left = total;
    let mut out = Vec::new();
    for e in entries {
        if left <= target {
            break;
        }
        if e.bytes == 0 || e.used >= young_after || keep.iter().any(|k| *k == e.path) {
            continue;
        }
        left -= e.bytes;
        out.push(e);
    }
    out
}

/// Removes the least recently used of `entries` until they hold at most nine tenths of `most`, when they hold more than
/// `most`: none that is `young`, and none that `keep` names. One that can't be removed stays.
pub(crate) fn evict(entries: &[Entry], most: u64, young: Duration, keep: &[&Path]) {
    let young_after = SystemTime::now()
        .checked_sub(young)
        .unwrap_or(SystemTime::UNIX_EPOCH);
    for e in over(entries, most, young_after, keep) {
        if remove(&e.path).is_ok() && e.sealed {
            let _ = std::fs::remove_file(crate::seal_path(&e.path));
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    fn at(secs: u64) -> SystemTime {
        SystemTime::UNIX_EPOCH + Duration::from_secs(secs)
    }

    fn e(name: &str, bytes: u64, used: u64) -> Entry {
        Entry {
            path: PathBuf::from(name),
            sealed: false,
            bytes,
            used: at(used),
        }
    }

    /// spec 007 FR9: over the limit, the least recently used entries go until nine tenths of it are left; young and kept
    /// ones stay; within it nothing goes.
    #[test]
    fn the_oldest_entries_go_first_down_to_nine_tenths() {
        let all = [
            e("empty", 0, 0),
            e("a", 40, 1),
            e("b", 40, 2),
            e("c", 40, 3),
            e("d", 40, 4),
        ];
        let names = |v: Vec<&Entry>| -> Vec<String> {
            v.iter().map(|e| e.path.display().to_string()).collect()
        };
        // 160 bytes where 100 may be: a and b go, leaving 80 (under nine tenths, 90).
        assert_eq!(names(over(&all, 100, at(100), &[])), ["a", "b"]);
        assert!(over(&all, 160, at(100), &[]).is_empty());
        // `a` is kept and `d` too young: b and c go instead, as far as needed.
        let kept = Path::new("a");
        assert_eq!(names(over(&all, 100, at(4), &[kept])), ["b", "c"]);
    }

    /// Makes `p`, a file or a directory, `secs` seconds older than anything that is [`YOUNG`].
    pub(crate) fn aged(p: &Path, secs: u64) {
        let old = SystemTime::now() - YOUNG - Duration::from_secs(secs);
        #[cfg(unix)]
        let file = std::fs::File::open(p).unwrap();
        #[cfg(windows)]
        let file = {
            use std::os::windows::fs::OpenOptionsExt;
            const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
            const FILE_WRITE_ATTRIBUTES: u32 = 0x0100;
            let mut open = std::fs::OpenOptions::new();
            open.access_mode(FILE_WRITE_ATTRIBUTES);
            open.custom_flags(FILE_FLAG_BACKUP_SEMANTICS);
            open.open(p).unwrap()
        };
        file.set_modified(old).unwrap();
    }

    /// spec 007 FR9: a directory counts whole and goes whole, and a file with its seal; a young entry stays. A link goes, and
    /// not what it leads to.
    #[test]
    fn whole_old_entries_go_and_only_those() {
        let d = std::env::temp_dir().join(format!("slean-lru-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (pkg, x, y) = (d.join("pkg"), d.join("pkg/x"), d.join("y"));
        std::fs::create_dir_all(&pkg).unwrap();
        std::fs::write(&x, vec![0u8; 3000]).unwrap();
        std::fs::write(&y, vec![0u8; 1000]).unwrap();
        let all = || entries(listed(&d));
        let held = || all().iter().map(|e| e.bytes).sum::<u64>();
        assert_eq!(held(), 4000);
        // Everything was just written.
        evict(&all(), 1000, YOUNG, &[]);
        assert_eq!(held(), 4000);
        for p in [&x, &pkg] {
            aged(p, 60);
        }
        evict(&all(), 1500, YOUNG, &[]);
        assert!(!pkg.exists() && y.exists());
        // Its seal says when `older` was used, and one of nothing goes as any file.
        let (old, older) = (d.join("old"), d.join("older"));
        let (seal, nothing_s) = (crate::seal_path(&older), d.join("nothing.seal"));
        for (path, age) in [(&old, 60), (&older, 180), (&seal, 30), (&nothing_s, 90)] {
            std::fs::write(path, vec![0u8; 1000]).unwrap();
            aged(path, age);
        }
        assert_eq!(
            all().iter().map(|e| &e.path).collect::<Vec<_>>(),
            [&nothing_s, &old, &older, &y]
        );
        evict(&all(), 4000, YOUNG, &[]);
        assert!(!nothing_s.exists() && !old.exists() && older.exists() && seal.exists());
        evict(&all(), 1500, YOUNG, &[]);
        assert!(!older.exists() && !seal.exists() && y.exists());
        #[cfg(unix)]
        {
            let link = d.join("link");
            std::fs::create_dir_all(&pkg).unwrap();
            std::fs::write(&x, b"x").unwrap();
            std::os::unix::fs::symlink(&pkg, &link).unwrap();
            remove(&link).unwrap();
            assert!(!link.exists() && x.exists());
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}
