//! spec 010 FR131: blocks of 32 KiB to 2 MiB, which all threads share. A binary of its own: it measures the whole process.
//! Not in a `memcheck` build, whose blocks of these sizes are the C library's.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{MEDIUM_MAX, RustAlloc, heap_stats, purge_delay_ms, trim_system_heap};
use slean_test_env::in_memory;
use std::time::Duration;

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

const KIB: usize = 1 << 10;
const MIB: usize = 1 << 20;

/// What so many segments may have in wine beside what's counted on ([`slean_test_env::in_wine`]): nothing anywhere else.
fn in_wine(segments: usize) -> usize {
    match slean_test_env::in_wine() {
        true => segments * 2 * MIB,
        false => 0,
    }
}

/// Blocks of all sizes that there are here, `of` bytes together, each written to its end.
fn blocks(of: usize) -> Vec<Vec<u8>> {
    let sizes = [40 * KIB, 64 * KIB, 100 * KIB, 300 * KIB, MIB, 2 * MIB];
    let each = sizes.iter().cycle().scan(0, |all, &size| {
        *all += size;
        (*all <= of).then(|| vec![7; size])
    });
    each.collect()
}

/// spec 010 FR131: what blocks had that threads have freed goes back after the purge delay, whoever made them, on Linux, macOS and Windows alike: once any thread frees another one, as where nobody ever lies down; and until then it's
/// there for who asks next. Who wants zeros gets them, also where others have written, and they take no memory where nobody has. Of blocks side by side all goes back, though they're freed one after the other: also a page that two of them
/// have a part of. And the census counts the blocks.
#[test]
fn what_shared_blocks_had_goes_back() {
    // SAFETY: set before any thread of this binary reads the environment for it.
    unsafe { std::env::set_var("SLEAN_TUNE", "purge-delay-ms=300") };
    const { assert!(MEDIUM_MAX < 40 * KIB) };
    let all = 256 * MIB;
    let before = in_memory();
    let alike =
        |many: usize, byte: u8| -> Vec<Vec<u8>> { (0..many).map(|_| vec![byte; MIB]).collect() };
    let empty = alike(256, 0);
    let counted = heap_stats().shared;
    assert!(counted.live >= all, "{counted:?}");
    let held = in_memory().saturating_sub(before);
    assert!(
        held < all / 8 + in_wine(counted.segments),
        "{held} bytes for zeros"
    );
    assert!(
        empty
            .iter()
            .all(|table| table.iter().all(|&byte| byte == 0))
    );
    drop(empty);
    let round = || {
        let made = std::thread::scope(|s| {
            let threads = [(); 4].map(|()| s.spawn(|| blocks(all / 4)));
            threads.map(|thread| thread.join().expect("its blocks"))
        });
        let live: usize = made.iter().flatten().map(Vec::len).sum();
        let held = in_memory().saturating_sub(before);
        let counted = heap_stats().shared;
        let most = live + 48 * MIB + in_wine(counted.segments);
        assert!((live..most).contains(&held), "{held} for {live}");
        // (whole units of 64 KiB)
        assert!(
            (live..live + live / 2).contains(&counted.live),
            "{live}: {counted:?}"
        );
        live
    };
    let live = round();
    assert_eq!(heap_stats().shared.live, 0, "all are freed");
    let kept = in_memory().saturating_sub(before);
    assert!(
        kept > live / 2,
        "{kept} of {live}: it's there for who asks next"
    );
    let zeros: Vec<Vec<u8>> = (0..100).map(|i| vec![0; (40 + i) * KIB]).collect();
    assert!(zeros.iter().flatten().all(|&byte| byte == 0));
    drop(zeros);
    // (as many as at first, by one thread: how many segments blocks of several sizes need differs with the order in which threads come)
    let segments = heap_stats().shared.segments;
    let again = alike(256, 7);
    assert_eq!(heap_stats().shared.segments, segments, "the same ones");
    drop(again);
    // (longer than the delay, and than the second that whoever frees a block lets pass after the last look)
    std::thread::sleep(Duration::from_millis(1100 + u64::from(purge_delay_ms())));
    drop(vec![1; 100 * KIB]);
    let little_stays = || {
        let left = in_memory().saturating_sub(before);
        let most = live / 8 + in_wine(heap_stats().shared.segments);
        assert!(left < most, "{left} of {live} bytes stay");
    };
    little_stays();
    // (and it comes again; where a process gives back what it has between two requests that's all at once)
    round();
    assert!(heap_stats().shared.free_pages > live / 2);
    trim_system_heap();
    assert_eq!(heap_stats().shared.free_pages, 0);
    little_stays();

    let before = in_memory();
    let side_by_side: Vec<Vec<u8>> = (0..4096).map(|_| vec![9; 64 * KIB]).collect();
    let (even, odd): (Vec<_>, Vec<_>) = side_by_side
        .into_iter()
        .enumerate()
        .partition(|(i, _)| i % 2 == 0);
    for half in [even, odd] {
        drop(half);
        trim_system_heap();
    }
    let left = in_memory().saturating_sub(before);
    // (a page of each would be 16 MiB)
    let most = 4 * MIB + in_wine(heap_stats().shared.segments);
    assert!(left < most, "{left} bytes stay of blocks side by side");
}
