//! spec 007 FR9: keeping a cache directory under a budget, least recently used entries first, and
//! what `slean gc` reports. A directory's entries are its top-level files and directories (a
//! directory counts whole: its bytes summed, its newest modification time its use), so that no
//! entry is ever left half removed. Entries modified in the last [`YOUNG`] are never removed: a
//! process may still be writing or about to rename them.

use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// Entries younger than this are kept whatever the budget.
pub const YOUNG: Duration = Duration::from_secs(600);

/// One top-level entry of a cache directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub path: PathBuf,
    pub bytes: u64,
    /// The newest modification time in it.
    pub used: SystemTime,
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

/// spec 007 FR9: the caches' shares of their total budget, in 17ths: proof terms 12, CDN objects 2, plugin
/// shims 2, module summaries 1 (of the default 4.25 GiB: 3, 0.5, 0.5 and 0.25 GiB; the module summaries are
/// slean-olean's records of the module files a region import maps).
/// Proof terms hold most of a Mathlib build's (3.5-4 GB, perf-meta). The region cache's 51 100ths of
/// 25 GiB and the unpacked compact databases' 4 49ths went with them (spec 017 DEC-9: modules are
/// read from packs), and so did the 8 45ths of Lake's snapshots of elaborations (spec 043 DEC-8) and the
/// library-search indexes' 20 37ths (spec 017 DEC-9).
pub const SHARES: &[(&str, u64)] = &[
    ("proofs", 12),
    ("cdn", 2),
    ("plugin-shims", 2),
    ("module-summaries", 1),
];

/// spec 007 FR9: the budget of `load-lists/`, besides the shares: files of what `lean` loads in memory
/// (spec 015 FR77), a few hundred bytes a module.
pub const LOAD_LISTS_BUDGET: u64 = 64 << 20;

/// The denominator of [`SHARES`].
const PARTS: u64 = 17;

/// spec 007 FR9: the module summaries' budget (`module-summaries/`, slean-olean's logs of what an
/// import reads of each module file): their share, unless `SLEAN_TUNE=module-summaries-max-bytes`.
pub fn module_summaries_budget() -> u64 {
    crate::tune("module-summaries-max-bytes").unwrap_or_else(|| budget("module-summaries"))
}

/// The caches' total budget: `SLEAN_TUNE=cache-max-gb` (a decimal number of GiB), else 4.25 GiB.
pub fn total_budget() -> u64 {
    crate::tune::<f64>("cache-max-gb")
        .filter(|g| g.is_finite() && *g >= 0.0)
        .map_or(17 << 28, |g| (g * (1u64 << 30) as f64) as u64)
}

/// spec 007 FR9: the default budget of the cache `name` (a directory of the cache root): its share of
/// [`total_budget`] ([`SHARES`]); a cache's own knob overrides it. 0 for a cache with no share.
pub fn budget(name: &str) -> u64 {
    budget_of(name, total_budget())
}

/// [`budget`] out of a total of `total` bytes.
pub fn budget_of(name: &str, total: u64) -> u64 {
    SHARES
        .iter()
        .find(|(n, _)| *n == name)
        .map_or(0, |(_, s)| total / PARTS * s)
}

/// The bytes `p` holds: a file's, or a directory's files summed.
pub fn size(p: &Path) -> u64 {
    measure(p).0
}

/// The top-level entries of `dir`, least recently used first (none when it does not exist).
pub fn entries(dir: &Path) -> Vec<Entry> {
    let mut out: Vec<Entry> = std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| {
            let path = e.path();
            let (bytes, used) = measure(&path);
            Entry { path, bytes, used }
        })
        .collect();
    out.sort_by(|a, b| a.used.cmp(&b.used).then_with(|| a.path.cmp(&b.path)));
    out
}

/// The bytes `dir` holds (0 when it does not exist).
pub fn usage(dir: &Path) -> u64 {
    entries(dir).iter().map(|e| e.bytes).sum()
}

/// Which of `entries` (least recently used first) to remove so that what is left holds at most
/// nine tenths of `max_bytes`, sparing the ones used after `young_after` and those `keep` names:
/// over the budget, the oldest go first. Nothing when the whole fits under `max_bytes`, or when
/// `max_bytes` is 0 (no budget).
pub fn over_budget<'a>(
    entries: &'a [Entry],
    max_bytes: u64,
    young_after: SystemTime,
    keep: &[&Path],
) -> Vec<&'a Entry> {
    let total: u64 = entries.iter().map(|e| e.bytes).sum();
    if max_bytes == 0 || total <= max_bytes {
        return Vec::new();
    }
    let target = max_bytes / 10 * 9;
    let mut left = total;
    let mut out = Vec::new();
    for e in entries {
        if left <= target {
            break;
        }
        if e.used >= young_after || keep.iter().any(|k| *k == e.path) {
            continue;
        }
        left -= e.bytes;
        out.push(e);
    }
    out
}

/// spec 007 FR9: keeps `dir` under `max_bytes` (0: no budget), removing its least recently used
/// top-level entries past nine tenths of it, never one modified in the last [`YOUNG`] or one
/// `keep` names. Returns the entries removed and their bytes; a removal that fails is skipped.
pub fn evict_lru(dir: &Path, max_bytes: u64, keep: &[&Path]) -> (usize, u64) {
    let all = entries(dir);
    let young_after = SystemTime::now()
        .checked_sub(YOUNG)
        .unwrap_or(SystemTime::UNIX_EPOCH);
    let (mut n, mut freed) = (0, 0);
    for e in over_budget(&all, max_bytes, young_after, keep) {
        let gone = if e.path.is_dir() {
            std::fs::remove_dir_all(&e.path)
        } else {
            std::fs::remove_file(&e.path)
        };
        if gone.is_ok() {
            n += 1;
            freed += e.bytes;
        }
    }
    (n, freed)
}

/// spec 017 FR76: removes `exact-index/` from the cache root, where slean up to 1.9.0 kept library search's
/// trees: they held addresses, and nothing reads them any more. Whoever searches the library is who may have it.
pub fn remove_search_trees() {
    if let Some(root) = crate::cache_root() {
        let _ = std::fs::remove_dir_all(root.join(SEARCH_TREES));
    }
}

/// [`remove_search_trees`]'s directory.
const SEARCH_TREES: &str = "exact-index";

/// What `slean gc` removes outright (spec 007 FR9): entries of the cache root no version of slean
/// reads any more (the relational database's `db/` and `hydrated/`, the region cache's `regions/`
/// (spec 017 DEC-9), Lake's snapshots of elaborations `incr/` (spec 043 DEC-8), `lean --version` answers kept in
/// the root before `lean-version/` and in `lean-version/` before each workspace kept its own (spec
/// 031 FR111), records of validated `.olean` files of another format than
/// `validated`, the current one's file name), and the secrets of before spec 007 FR2 in the
/// configuration directory.
pub fn stale_entries(root: &Path, config: Option<&Path>, validated: &str) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(root).into_iter().flatten().flatten() {
        let name = e.file_name().to_string_lossy().to_string();
        let old_validated = name.starts_with("olean-validated-v")
            && name != validated
            && !name
                .strip_prefix(validated)
                .is_some_and(|s| s.starts_with('.'));
        if name == "db"
            || name == "hydrated"
            || name == SEARCH_TREES
            || name == "images"
            || name == "incr"
            || name == "regions"
            || name == "unpacked-db"
            || name == "lean-version"
            || name.starts_with("lean-version-")
            || old_validated
        {
            out.push(e.path());
        }
    }
    if let Some(c) = config {
        for k in ["image-key", "seal.key", "olean-validated.key"] {
            if c.join(k).exists() {
                out.push(c.join(k));
            }
        }
    }
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(secs: u64) -> SystemTime {
        SystemTime::UNIX_EPOCH + Duration::from_secs(secs)
    }

    fn e(name: &str, bytes: u64, used: u64) -> Entry {
        Entry {
            path: PathBuf::from(name),
            bytes,
            used: at(used),
        }
    }

    /// spec 007 FR9: over the budget, the least recently used entries go until nine tenths of it
    /// are left; young and kept entries stay; under the budget (or with none) nothing goes.
    #[test]
    fn the_oldest_entries_go_first_down_to_nine_tenths() {
        let all = [e("a", 40, 1), e("b", 40, 2), e("c", 40, 3), e("d", 40, 4)];
        let names = |v: Vec<&Entry>| -> Vec<String> {
            v.iter().map(|e| e.path.display().to_string()).collect()
        };
        // 160 bytes over a 100-byte budget: a and b go, leaving 80 (under nine tenths, 90).
        assert_eq!(names(over_budget(&all, 100, at(100), &[])), ["a", "b"]);
        assert!(over_budget(&all, 160, at(100), &[]).is_empty());
        assert!(over_budget(&all, 0, at(100), &[]).is_empty());
        // `a` is kept and `d` too young: b and c go instead, as far as needed.
        let kept = Path::new("a");
        assert_eq!(names(over_budget(&all, 100, at(4), &[kept])), ["b", "c"]);
    }

    /// spec 007 FR9: the shares split the total budget: 4.25 GiB gives proof terms 3, CDN
    /// objects and shims 0.5 GiB each; an unknown cache (the region cache's, the unpacked databases',
    /// the import images', Lake's snapshots of elaborations) gets none.
    #[test]
    fn the_default_budgets_add_up_to_the_total() {
        let total = 17u64 << 28;
        let sum: u64 = SHARES.iter().map(|(n, _)| budget_of(n, total)).sum();
        assert_eq!(sum, total);
        assert_eq!(budget_of("regions", total), 0);
        assert_eq!(budget_of("images", total), 0);
        assert_eq!(budget_of("incr", total), 0);
        assert_eq!(budget_of("proofs", total), 3 << 30);
        assert_eq!(budget_of("exact-index", total), 0);
        assert_eq!(budget_of("unpacked-db", total), 0);
        assert_eq!(budget_of("cdn", total), 1 << 29);
        assert_eq!(budget_of("plugin-shims", total), 1 << 29);
        assert_eq!(budget_of("module-summaries", total), 1 << 28);
        assert_eq!(budget_of("durations", total), 0);
        assert_eq!(module_summaries_budget(), budget("module-summaries"));
    }

    /// spec 007 FR9: `slean gc` removes the dead directories (import images', spec 011 DEC-4, and
    /// the region cache's and the unpacked databases', spec 017 DEC-9, among them), the old `lean --version` answers (in the root, and the `lean-version/` directory
    /// spec 031 FR111 retired), other formats' validated-olean records and the old secrets,
    /// nothing else.
    #[test]
    fn stale_entries_are_the_dead_ones_only() {
        let d = std::env::temp_dir().join(format!("slean-config-stale-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (root, conf) = (d.join("cache"), d.join("conf"));
        for p in [
            "db",
            "hydrated",
            "images",
            "exact-index",
            "incr",
            "regions",
            "unpacked-db",
            "lean-version",
        ] {
            std::fs::create_dir_all(root.join(p)).unwrap();
        }
        for f in [
            "lean-version-1-2",
            "olean-validated-v1",
            "olean-validated-v1.idx",
            "olean-validated-v2",
            "olean-validated-v2.idx",
        ] {
            std::fs::write(root.join(f), b"").unwrap();
        }
        std::fs::create_dir_all(&conf).unwrap();
        for f in ["key", "seal.key", "image-key"] {
            std::fs::write(conf.join(f), b"").unwrap();
        }
        let names: Vec<String> = stale_entries(&root, Some(&conf), "olean-validated-v2")
            .iter()
            .map(|p| {
                p.strip_prefix(&d)
                    .unwrap()
                    .display()
                    .to_string()
                    .replace('\\', "/")
            })
            .collect();
        assert_eq!(
            names,
            [
                "cache/db",
                "cache/exact-index",
                "cache/hydrated",
                "cache/images",
                "cache/incr",
                "cache/lean-version",
                "cache/lean-version-1-2",
                "cache/olean-validated-v1",
                "cache/olean-validated-v1.idx",
                "cache/regions",
                "cache/unpacked-db",
                "conf/image-key",
                "conf/seal.key",
            ]
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 007 FR9: a directory entry counts whole and goes whole; a young entry stays.
    #[test]
    fn evict_lru_removes_whole_old_entries_only() {
        let d = std::env::temp_dir().join(format!("slean-config-lru-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("pkg")).unwrap();
        std::fs::write(d.join("pkg").join("x"), vec![0u8; 3000]).unwrap();
        std::fs::write(d.join("y"), vec![0u8; 1000]).unwrap();
        assert_eq!(usage(&d), 4000);
        // Everything was just written: nothing is old enough to go.
        assert_eq!(evict_lru(&d, 1000, &[]), (0, 0));
        // Made old (in the past by more than YOUNG), the directory goes whole and first.
        let old = SystemTime::now() - YOUNG - Duration::from_secs(60);
        for p in [d.join("pkg").join("x"), d.join("pkg")] {
            #[cfg(unix)]
            std::fs::File::open(&p).unwrap().set_modified(old).unwrap();
            #[cfg(windows)]
            {
                use std::os::windows::fs::OpenOptionsExt;
                const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
                const FILE_WRITE_ATTRIBUTES: u32 = 0x0100;
                std::fs::OpenOptions::new()
                    .access_mode(FILE_WRITE_ATTRIBUTES)
                    .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
                    .open(&p)
                    .unwrap()
                    .set_modified(old)
                    .unwrap();
            }
        }
        assert_eq!(evict_lru(&d, 1500, &[]), (1, 3000));
        assert!(!d.join("pkg").exists() && d.join("y").exists());
        let _ = std::fs::remove_dir_all(&d);
    }
}
