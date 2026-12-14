//! spec 038 FR7 (DEC-2: an ephemeral cache): the region cache sheds the entries unused for its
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

/// spec 038 FR7: `collect_garbage(30)` removes the entries neither used nor written for 30 days
/// (an entry whose archive was read since stays), stale fill locks, and nothing that is not an
/// entry, whatever its name.
#[test]
fn the_region_cache_sheds_entries_unused_for_its_retention() {
    let tmp = std::env::temp_dir().join(format!("slean-db-gc-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let cache = tmp.join("cache");
    // SAFETY: the test's only thread at this point; the cache root is read once, after this.
    unsafe { std::env::set_var("SLEAN_REGION_CACHE", &cache) };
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
    assert_eq!(slean_db::native::collect_garbage(30), 1);
    assert!(!cache.join(stale).exists());
    assert!(cache.join(used).join(".slean-regions").is_file());
    assert!(cache.join(fresh).join(".slean-regions").is_file());
    assert!(cache.join(foreign).join("notes.txt").is_file());
    assert!(!cache.join(".fill-00.lock").exists());
    // 0 days: keep everything.
    entry(&cache, stale, Some((40, 40)));
    assert_eq!(slean_db::native::collect_garbage(0), 0);
    assert!(cache.join(stale).exists());
    std::fs::remove_dir_all(&tmp).unwrap();
}
