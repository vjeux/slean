//! spec 010 FR55: a heap's sparse segments, given up when it collects everything between requests
//! (`collect_all_free`), are adopted by the next heap short of a page, whose allocations use their
//! pages' free blocks before a fresh segment.

use slean_rt_core::alloc::{
    RustAlloc, alloc_small, collect_all_free, donated_segments, free_small, heap_stats,
};
use std::collections::HashSet;
use std::sync::{Arc, Barrier, Mutex};

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

/// The 4 MiB segment holding `p`.
fn segment(p: usize) -> usize {
    p & !((4 << 20) - 1)
}

/// spec 010 FR55: a thread fills pages with 32-byte objects, frees seven of eight and collects
/// everything: its segment, now sparse, is given up, and the thread allocates nothing more until
/// another thread is done. That thread's first object comes from the given-up segment, which its
/// heap (with no free page of its own) adopted; it then frees the first thread's objects (its own
/// blocks now, freed locally) and the census counts no donated segment and the segment as its
/// heap's.
#[test]
fn a_sparse_segment_given_up_is_adopted_by_the_next_heap_short_of_a_page() {
    let gate = Arc::new(Barrier::new(2));
    let kept: Arc<Mutex<Vec<usize>>> = Arc::new(Mutex::new(Vec::with_capacity(8_000)));
    let (gate_a, kept_a) = (gate.clone(), kept.clone());
    let a = std::thread::spawn(move || {
        let mut kept = kept_a.lock().unwrap();
        let mut all = Vec::with_capacity(40_000);
        // SAFETY: blocks of this allocator, each freed once (here or by the other thread).
        unsafe {
            for _ in 0..40_000 {
                all.push(alloc_small(32) as usize);
            }
            for (i, p) in all.iter().enumerate() {
                if i % 8 == 0 {
                    kept.push(*p);
                } else {
                    free_small(*p as *mut _);
                }
            }
        }
        drop(kept);
        collect_all_free();
        // given up: nothing allocated on this thread until the other one is done
        gate_a.wait();
        gate_a.wait();
        drop(all);
    });
    let (gate_b, kept_b) = (gate.clone(), kept.clone());
    let b = std::thread::spawn(move || {
        gate_b.wait();
        assert!(donated_segments() >= 1, "the sparse segment was given up");
        let kept = std::mem::take(&mut *kept_b.lock().unwrap());
        let segs: HashSet<usize> = kept.iter().map(|p| segment(*p)).collect();
        // SAFETY: as above: the other thread's blocks, freed once here.
        unsafe {
            let p = alloc_small(32) as usize;
            assert!(
                segs.contains(&segment(p)),
                "the new heap's first object lies in the segment the other heap gave up"
            );
            for q in &kept {
                free_small(*q as *mut _);
            }
            free_small(p as *mut _);
        }
        assert_eq!(
            donated_segments(),
            0,
            "the new heap adopted the donated segment"
        );
        let s = heap_stats();
        assert_eq!(s.donated.segments, 0, "{s}");
        gate_b.wait();
    });
    b.join().unwrap();
    a.join().unwrap();
}
