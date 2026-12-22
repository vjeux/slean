//! A thread's persistent heap (spec 010 FR64): this binary allocates from slean-rt-core's heap
//! explicitly (its global allocator is the C library's), so the census sees only what it does. A
//! binary of its own: it counts the whole process's heaps, its tests one at a time.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{
    HeapKind, HeapStats, HeapUse, alloc_small, free_small, heap_stats, persistent,
};
use slean_rt_core::lean::lean_object;

/// The tests count the whole process's heaps: one at a time.
static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn alloc64() -> usize {
    // SAFETY: a fresh 64-byte block, written in full so that its page is resident.
    unsafe {
        let p = alloc_small(64) as *mut u8;
        p.write_bytes(1, 64);
        p as usize
    }
}

fn free(p: usize) {
    // SAFETY: a block `alloc64` returned, freed once, on the thread that allocated it.
    unsafe { free_small(p as *mut lean_object) };
}

/// The calling thread's heap's usage, and its persistent heap's, if any (in this binary only the
/// thread under test makes one).
fn usage(s: &HeapStats) -> (HeapUse, Option<HeapUse>) {
    let mine = s
        .heaps
        .iter()
        .find(|h| h.mine)
        .map(|h| h.usage)
        .unwrap_or_default();
    let persistent = s
        .heaps
        .iter()
        .find(|h| h.kind == HeapKind::Persistent && h.tid != 0)
        .map(|h| h.usage);
    (mine, persistent)
}

/// spec 010 FR64: 64 MiB of 64-byte blocks, one in 16 kept, the others freed. Made in
/// `persistent`, the kept blocks leave the thread's heap with almost nothing live and few free
/// blocks in its pages, and sit densely in the persistent heap (its free blocks in pages far under
/// its live). The positive control, the same blocks kept without `persistent`: they keep their
/// pages, with fifteen free blocks for each live one.
#[test]
fn objects_made_persistent_keep_no_page_of_the_objects_that_die() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    std::thread::spawn(|| {
        const N: usize = 1 << 20;
        const KEEP_EVERY: usize = 16;
        let mut kept = Vec::with_capacity(N / KEEP_EVERY);
        let mut dying = Vec::with_capacity(N);
        for i in 0..N {
            let p = alloc64();
            if i % KEEP_EVERY == 0 {
                kept.push(p);
            } else {
                dying.push(p);
            }
        }
        dying.drain(..).for_each(free);
        let (mine, _) = usage(&heap_stats());
        assert!(
            mine.free_in_pages > 10 * mine.live,
            "kept in the thread's heap, the blocks keep their pages: {mine:?}"
        );
        kept.drain(..).for_each(free);
        for i in 0..N {
            if i % KEEP_EVERY == 0 {
                kept.push(persistent(alloc64));
            } else {
                dying.push(alloc64());
            }
        }
        dying.drain(..).for_each(free);
        let (mine, persistent_use) = usage(&heap_stats());
        let persistent_use = persistent_use.expect("the thread's persistent heap");
        assert!(
            mine.live < 1 << 20 && mine.free_in_pages < 4 << 20,
            "the thread's heap keeps the pages of the objects that died: {mine:?}"
        );
        let kept_bytes = kept.len() * 64;
        assert!(
            persistent_use.live >= kept_bytes && persistent_use.free_in_pages < kept_bytes / 8,
            "the persistent heap holds the kept blocks densely: {persistent_use:?}"
        );
        kept.drain(..).for_each(free);
    })
    .join()
    .unwrap();
}

/// spec 010 FR64: a thread's persistent heap, abandoned when the thread exits (with a block it
/// made there still live), is adopted by another thread's `persistent` only, never as a thread's
/// heap: a second thread allocating, then allocating in `persistent`, leaves no persistent heap
/// abandoned and has a heap of the usual kind.
#[test]
fn an_abandoned_persistent_heap_is_adopted_as_a_persistent_heap() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let left = std::thread::spawn(|| persistent(alloc64)).join().unwrap();
    let abandoned = |s: &HeapStats| {
        s.heaps
            .iter()
            .any(|h| h.kind == HeapKind::Persistent && h.tid == 0)
    };
    let before = heap_stats();
    assert!(
        abandoned(&before),
        "the exited thread's persistent heap is abandoned: {before}"
    );
    std::thread::spawn(move || {
        let a = alloc64();
        let p = persistent(alloc64);
        let s = heap_stats();
        assert!(
            !abandoned(&s),
            "the persistent heap was adopted by the second thread's `persistent`: {s}"
        );
        assert!(
            s.heaps.iter().any(|h| h.mine && h.kind == HeapKind::Thread),
            "the thread's own heap is not a persistent one: {s}"
        );
        free(p);
        free(a);
        free(left);
    })
    .join()
    .unwrap();
}
