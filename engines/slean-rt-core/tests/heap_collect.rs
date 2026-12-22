//! Workers that stay give back what other threads freed into their heaps (spec 010 FR16): this
//! binary allocates from slean-rt-core's heap explicitly (its global allocator is the C
//! library's). A binary of its own: it counts the process's segments.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{alloc_small, collect, free_small, segment_count};
use std::sync::{Arc, Barrier, Mutex};

/// spec 010 FR16: a pool of 64 workers that stay, where 4 of them do heavy work each round (16 MiB
/// of blocks, which the main thread frees once the round is over, into the workers' heaps) and
/// the heavy work moves to other workers every round: with each worker calling `collect` as a
/// round starts, the pool maps no segments once the first rounds have. Without it, the blocks
/// freed into a worker's heap stayed there, uncollected, until that worker did heavy work again,
/// so every worker kept the memory of the heaviest round it had done (the positive control:
/// about 190 more segments by the last round; a daemon's 166 workers grew 9 MB per request).
#[test]
fn workers_give_back_what_other_threads_freed() {
    const THREADS: usize = 64;
    const HEAVY: usize = 4;
    const ROUNDS: usize = 2 * THREADS / HEAVY;
    let start = Arc::new(Barrier::new(THREADS + 1));
    let done = Arc::new(Barrier::new(THREADS + 1));
    let kept: Arc<Mutex<Vec<usize>>> = Arc::new(Mutex::new(Vec::new()));
    let workers: Vec<_> = (0..THREADS)
        .map(|t| {
            let (start, done, kept) = (start.clone(), done.clone(), kept.clone());
            std::thread::spawn(move || {
                for r in 0..ROUNDS {
                    start.wait();
                    collect();
                    let n = if (t + r * HEAVY) % THREADS < HEAVY {
                        60_000
                    } else {
                        200
                    };
                    // the sizes move from round to round, so the bins do too
                    let shift = (r * 13 + t) % 48;
                    let mine: Vec<usize> = (0..n)
                        .map(|i| {
                            // SAFETY: a fresh block of 16 to 520 bytes (a multiple of 8).
                            unsafe { alloc_small(16 + ((i + shift) % 64) * 8) as usize }
                        })
                        .collect();
                    kept.lock().unwrap().extend(mine);
                    done.wait();
                }
            })
        })
        .collect();
    let mut settled = 0;
    for r in 0..ROUNDS {
        start.wait();
        done.wait();
        for p in kept.lock().unwrap().drain(..) {
            // SAFETY: freed once, by another thread than the one that allocated it.
            unsafe { free_small(p as *mut slean_rt_core::lean::lean_object) };
        }
        if r == 3 {
            settled = segment_count();
        }
    }
    for w in workers {
        w.join().unwrap();
    }
    let grown = segment_count() - settled;
    assert!(
        grown < 32,
        "{grown} segments mapped in {} rounds after the first 4 ({settled} then): workers must give back what other threads freed into their heaps",
        ROUNDS - 4
    );
}
