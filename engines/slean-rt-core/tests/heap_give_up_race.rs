//! Giving segments up and taking them while other threads free into their pages (spec 010 FR54):
//! this binary allocates from slean-rt-core's heap explicitly (its global allocator is the C
//! library's). A binary of its own: it runs threads against one another.

use std::sync::{Arc, Mutex};

use slean_rt_core::alloc::{alloc_small, free_small, give_up_segments};
use slean_rt_core::lean::lean_object;

/// spec 010 FR54: rounds of threads that allocate blocks of several sizes, hand half of them to
/// other threads to free (remote frees, landing while their pages' segments are given up and
/// taken), free the rest themselves and give their segments up; every block is handed out once at
/// a time (a block's pattern, written at allocation, is intact when it is freed), and every
/// thread's allocations keep working on the segments other threads gave up.
#[test]
fn segments_given_up_and_taken_while_threads_free_into_them() {
    let handoff: Arc<Mutex<Vec<(usize, usize, u8)>>> = Arc::new(Mutex::new(Vec::new()));
    for round in 0..40u32 {
        let threads: Vec<_> = (0..8u32)
            .map(|t| {
                let handoff = handoff.clone();
                std::thread::spawn(move || {
                    let sizes = [16usize, 24, 32, 48, 64, 96, 256];
                    let mut mine = Vec::new();
                    for i in 0..20_000usize {
                        let size = sizes[(i + t as usize) % sizes.len()];
                        let tag = (i as u8) ^ (t as u8) ^ (round as u8) | 1;
                        // SAFETY: a fresh block of `size` bytes, written whole.
                        let p = unsafe { alloc_small(size) } as usize;
                        unsafe { (p as *mut u8).write_bytes(tag, size) };
                        if i % 2 == 0 {
                            mine.push((p, size, tag));
                        } else {
                            handoff.lock().unwrap().push((p, size, tag));
                        }
                        if i % 1000 == 999 {
                            // free what other threads handed over: remote frees
                            let theirs: Vec<_> = {
                                let mut h = handoff.lock().unwrap();
                                let n = h.len() / 2;
                                h.drain(..n).collect()
                            };
                            for (q, size, tag) in theirs {
                                // SAFETY: a block handed over once, freed once, here.
                                unsafe {
                                    let b = std::slice::from_raw_parts(q as *const u8, size);
                                    assert!(
                                        b.iter().all(|&x| x == tag),
                                        "a block handed over is intact"
                                    );
                                    free_small(q as *mut lean_object);
                                }
                            }
                        }
                        if i % 5000 == 4999 {
                            give_up_segments();
                        }
                    }
                    for (p, size, tag) in mine {
                        // SAFETY: freed once, by the thread that allocated it.
                        unsafe {
                            let b = std::slice::from_raw_parts(p as *const u8, size);
                            assert!(b.iter().all(|&x| x == tag), "a block kept is intact");
                            free_small(p as *mut lean_object);
                        }
                    }
                    give_up_segments();
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
    }
    for (q, size, tag) in handoff.lock().unwrap().drain(..) {
        // SAFETY: the blocks still handed over, each freed once, here.
        unsafe {
            let b = std::slice::from_raw_parts(q as *const u8, size);
            assert!(b.iter().all(|&x| x == tag), "a block handed over is intact");
            free_small(q as *mut lean_object);
        }
    }
}
