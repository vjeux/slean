//! The allocator's census (spec 010 FR34): this binary allocates from slean-rt-core's heap
//! explicitly (its global allocator is the C library's), so the census sees only what it does. A
//! binary of its own: it counts the whole process's heaps.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{
    HeapStats, HeapUse, alloc_small, free_small, heap_stats, segment_count,
};
use slean_rt_core::lean::lean_object;

fn mine(s: &HeapStats) -> HeapUse {
    s.heaps
        .iter()
        .find(|h| h.mine)
        .map(|h| h.usage)
        .unwrap_or_default()
}

/// Allocates `n` blocks of 64 bytes, each written so that its page is resident.
fn blocks(n: usize) -> Vec<usize> {
    (0..n)
        .map(|_| {
            // SAFETY: a fresh 64-byte block, written in full.
            unsafe {
                let p = alloc_small(64) as *mut u8;
                p.write_bytes(1, 64);
                p as usize
            }
        })
        .collect()
}

fn free_all(v: Vec<usize>) {
    for p in v {
        // SAFETY: each block allocated by `blocks`, freed once.
        unsafe { free_small(p as *mut lean_object) };
    }
}

/// spec 010 FR34: the census counts the blocks a thread holds as its heap's live bytes and, once
/// freed, as free bytes of its pages; another thread's heap shows its own live blocks while it
/// holds them, and the heap it leaves at its exit holding a block is abandoned with its free pages
/// given back; every segment's bytes are accounted for (live, free in pages, free pages, purged,
/// headers), the heaps and the pool adding up to the total, and the total's segments to every
/// segment mapped.
#[test]
fn the_census_accounts_for_every_heap_and_segment() {
    const N: usize = 200_000;
    let before = mine(&heap_stats());
    let held = blocks(N);
    let during = mine(&heap_stats());
    assert!(
        during.live >= before.live + N * 64,
        "live grew by the blocks held: {} -> {}",
        before.live,
        during.live
    );
    free_all(held);
    let after = mine(&heap_stats());
    assert!(
        after.live <= before.live + N * 64 / 10,
        "the freed blocks are no longer live: {} -> {}",
        during.live,
        after.live
    );
    assert!(
        after.free_in_pages + after.free_pages
            >= during.free_in_pages + during.free_pages + N * 64 * 9 / 10,
        "the freed blocks are free memory of the heap's pages"
    );

    // another thread's heap, while it holds blocks and after it exits
    let (ready_tx, ready_rx) = std::sync::mpsc::channel::<()>();
    let (go_tx, go_rx) = std::sync::mpsc::channel::<()>();
    let t = std::thread::spawn(move || {
        let mut held = blocks(N);
        ready_tx.send(()).unwrap();
        go_rx.recv().unwrap();
        // one block stays live, so that the heap keeps a segment when its thread exits (a heap
        // left empty gives its segments to the pool)
        held.pop();
        free_all(held);
    });
    ready_rx.recv().unwrap();
    let s = heap_stats();
    let other = s
        .heaps
        .iter()
        .find(|h| !h.mine && h.tid != 0 && h.usage.live >= N * 64)
        .copied();
    assert!(
        other.is_some(),
        "the other thread's heap holds its blocks:\n{s}"
    );
    go_tx.send(()).unwrap();
    t.join().unwrap();
    let s = heap_stats();
    let abandoned: Vec<_> = s.heaps.iter().filter(|h| h.tid == 0).collect();
    assert!(
        !abandoned.is_empty(),
        "the exited thread's heap is abandoned:\n{s}"
    );
    for h in &abandoned {
        assert!(h.usage.live >= 64, "the block it kept:\n{s}");
        assert_eq!(
            h.usage.free_pages, 0,
            "an abandoned heap's free pages were given back at its thread's exit:\n{s}"
        );
    }

    // every byte of every segment, and every segment
    let mut sum = s.pool;
    for h in &s.heaps {
        sum.live += h.usage.live;
        sum.free_in_pages += h.usage.free_in_pages;
        sum.untouched += h.usage.untouched;
        sum.free_pages += h.usage.free_pages;
        sum.purged += h.usage.purged;
        sum.segments += h.usage.segments;
    }
    assert_eq!(sum, s.total, "the heaps and the pool add up to the total");
    assert_eq!(
        s.total.segments,
        segment_count(),
        "every segment mapped is counted"
    );
    let t = s.total;
    assert_eq!(
        t.resident() + t.untouched + t.purged,
        t.segments * (4 << 20),
        "each segment's bytes are live, free in pages, untouched, free pages, purged or its header"
    );
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    assert!(s.malloc.is_some_and(|m| m.arena > 0), "glibc's mallinfo2");
    let text = s.to_string();
    assert!(text.starts_with("heaps: live "), "{text}");
    assert!(
        text.contains("(this thread)") && text.contains("(abandoned)"),
        "{text}"
    );
}

/// spec 010 FR34: the blocks another thread freed (onto their pages' remote lists, which only the
/// owning thread takes back, as it allocates) are not live in the census, though the owning thread
/// has not allocated since: they were counted live until it did, and a lake process whose sessions
/// were all freed showed 23.6 GB live for 5.8 GB.
#[test]
fn blocks_another_thread_freed_are_not_live() {
    const N: usize = 200_000;
    let before = mine(&heap_stats());
    let held = blocks(N);
    let during = mine(&heap_stats());
    assert!(
        during.live >= before.live + N * 64,
        "live grew by the blocks held: {} -> {}",
        before.live,
        during.live
    );
    std::thread::spawn(move || free_all(held)).join().unwrap();
    let after = mine(&heap_stats());
    assert!(
        after.live <= before.live + N * 64 / 10,
        "the blocks another thread freed are no longer live: {} -> {}",
        during.live,
        after.live
    );
}
