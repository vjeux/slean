//! Threads that come and go reuse the heaps of the threads that exited (spec 010 FR13): this
//! binary allocates from slean-rt-core's heap explicitly (its global allocator is the C
//! library's).

use slean_rt_core::alloc::{alloc_small, free_small, segment_count};

/// Some small objects on the thread's heap: half freed here, half returned (freed later by another
/// thread, into the heap of an exited thread).
fn work(t: usize) -> Vec<usize> {
    let mut keep = Vec::new();
    for i in 0..20_000usize {
        let sz = 16 + ((i * 7 + t) % 64) * 8;
        // SAFETY: a fresh block of `sz` bytes (a multiple of 8, at most 4096).
        let p = unsafe { alloc_small(sz) };
        if i % 2 == 0 {
            keep.push(p as usize);
        } else {
            // SAFETY: freed once, by the thread that allocated it.
            unsafe { free_small(p) };
        }
    }
    keep
}

/// A thread-local whose destructor allocates: touched before the thread's first allocation, it is
/// destroyed after the thread-local destructors registered later.
struct AllocatesWhenDropped;
impl Drop for AllocatesWhenDropped {
    fn drop(&mut self) {
        // SAFETY: a fresh block, freed at once.
        unsafe { free_small(alloc_small(64)) };
    }
}
thread_local! {
    static LATE: AllocatesWhenDropped = const { AllocatesWhenDropped };
}

/// spec 010 FR13: rounds of threads that allocate, free locally, hand blocks to another thread and
/// exit, some allocating from their thread-local destructors, map no new segments once the first
/// rounds have: every exiting thread's heap is abandoned and adopted by a later thread (a heap
/// adopted by an allocation in a late thread-local destructor was never abandoned again, and its
/// segments leaked at every thread exit).
#[test]
fn exiting_threads_leave_their_heaps_to_later_threads() {
    let round = |late: bool| {
        let kept: Vec<Vec<usize>> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..8)
                .map(|t| {
                    s.spawn(move || {
                        if late || t % 2 == 0 {
                            LATE.with(|_| {});
                        }
                        work(t)
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for p in kept.into_iter().flatten() {
            // SAFETY: freed once, by another thread than the one that allocated it.
            unsafe { free_small(p as *mut slean_rt_core::lean::lean_object) };
        }
    };
    for _ in 0..5 {
        round(false);
        round(true);
    }
    // Fragmentation may still map a few segments as rounds go on; a heap lost per exiting thread
    // maps at least one per thread, eight per round.
    let settled = segment_count();
    let rounds = 40;
    for _ in 0..rounds / 2 {
        round(false);
        round(true);
    }
    let grown = segment_count() - settled;
    assert!(
        grown < rounds,
        "{grown} segments mapped in {rounds} rounds: threads that exit must leave their heaps to the threads after them"
    );
}
