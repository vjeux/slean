//! spec 017 FR49 (DEC-2: an ephemeral cache): the region cache sheds the entries unused for its
//! retention, and nothing else.

use std::path::Path;
use std::time::{Duration, SystemTime};

fn entry(cache: &Path, name: &str, age_days: Option<(u64, u64)>) {
    let dir = cache.join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let f = std::fs::File::create(dir.join(".slean-regions")).unwrap();
    if let Some((accessed, modified)) = age_days {
        let ago = |d: u64| SystemTime::now() - Duration::from_secs(d * 86_400);
        f.set_times(
            std::fs::FileTimes::new()
                .set_accessed(ago(accessed))
                .set_modified(ago(modified)),
        )
        .unwrap();
    }
}

/// spec 017 FR49: `collect_garbage(30, 0)` removes the entries neither used nor written for 30 days
/// (an entry whose archive was read since stays), stale fill locks, and nothing that is not an
/// entry, whatever its name.
#[test]
fn the_region_cache_sheds_entries_unused_for_its_retention() {
    let tmp = std::env::temp_dir().join(format!("slean-db-gc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    // A cache home of the test's own; `cache` is its region cache.
    let home = tmp.join("cache-home");
    let cache = slean_base::cache_dir_in(&home, "regions");
    // SAFETY: the test's only thread at this point; the cache root is read once, after this.
    unsafe { std::env::set_var("XDG_CACHE_HOME", &home) };
    let (stale, used, fresh, foreign) = (
        "0123456789abcdef0123456789abcdef",
        "11111111111111111111111111111111",
        "22222222222222222222222222222222",
        "33333333333333333333333333333333",
    );
    entry(&cache, stale, Some((40, 40)));
    entry(&cache, used, Some((2, 40)));
    entry(&cache, fresh, None);
    // A directory named like an entry that holds something else is never touched.
    std::fs::create_dir_all(cache.join(foreign)).unwrap();
    let mine = std::fs::File::create(cache.join(foreign).join("notes.txt")).unwrap();
    let old = SystemTime::now() - Duration::from_secs(90 * 86_400);
    mine.set_times(
        std::fs::FileTimes::new()
            .set_accessed(old)
            .set_modified(old),
    )
    .unwrap();
    let lock = std::fs::File::create(cache.join(".fill-00.lock")).unwrap();
    lock.set_times(
        std::fs::FileTimes::new()
            .set_accessed(old)
            .set_modified(old),
    )
    .unwrap();
    assert_eq!(slean_db::native::collect_garbage(30, 0), 1);
    assert!(!cache.join(stale).exists());
    assert!(cache.join(used).join(".slean-regions").is_file());
    assert!(cache.join(fresh).join(".slean-regions").is_file());
    assert!(cache.join(foreign).join("notes.txt").is_file());
    assert!(!cache.join(".fill-00.lock").exists());
    // 0 days: keep everything.
    entry(&cache, stale, Some((40, 40)));
    assert_eq!(slean_db::native::collect_garbage(0, 0), 0);
    assert!(cache.join(stale).exists());
    // spec 017 FR49: past its bound, the least recently used entries go until the archives hold
    // nine tenths of it (a native build writes an entry a module it builds, faster than they age
    // out). Only ever on this test's own cache.
    assert!(slean_db::native::cache_root().is_some_and(|r| r.starts_with(&tmp)));
    for e in std::fs::read_dir(&cache).unwrap().flatten() {
        let _ = std::fs::remove_dir_all(e.path());
    }
    let sized = |name: &str, size: usize, days_ago: u64| {
        let dir = cache.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(".slean-regions");
        std::fs::write(&path, vec![0u8; size]).unwrap();
        let t = SystemTime::now() - Duration::from_secs(days_ago * 86_400);
        std::fs::File::options()
            .write(true)
            .open(&path)
            .unwrap()
            .set_times(std::fs::FileTimes::new().set_accessed(t).set_modified(t))
            .unwrap();
        dir
    };
    let a = sized("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", 1000, 3);
    let b = sized("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", 2000, 2);
    let c = sized("cccccccccccccccccccccccccccccccc", 3000, 1);
    // 6000 bytes held, 4500 allowed: the two least recently used go (down to 3000, under 4050).
    assert_eq!(slean_db::native::collect_garbage(30, 4500), 2);
    assert!(!a.exists() && !b.exists());
    assert!(c.join(".slean-regions").is_file());
    // Under the bound: nothing.
    assert_eq!(slean_db::native::collect_garbage(30, 4500), 0);
    std::fs::remove_dir_all(&tmp).unwrap();
}
