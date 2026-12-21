//! The census of a mostly free heap's live blocks (spec 010 FR34, `SLEAN_LOG=heap-survivors`):
//! this binary allocates from slean-rt-core's heap explicitly (its global allocator is the C
//! library's). A binary of its own: the log is read once a process.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{alloc_small, free_small, heap_stats};
use slean_rt_core::lean::{lean_object, lean_set_st_header};

/// spec 010 FR34: another thread allocates 64 MiB of 32-byte objects with tag 7 and one field and
/// frees all but one in 64: the census lists its heap (live under a quarter of its resident
/// memory) with those objects, about as many as it kept, as `ctor 7/1 st` blocks of 32 bytes
/// (the freed ones are not counted), keeping most of the 64 MiB free in their sparse pages. The positive control, the same thread's heap before it frees
/// them (every block live), is not listed.
#[test]
fn a_mostly_free_heaps_live_blocks_are_counted_by_kind() {
    // SAFETY: set before any thread of this binary reads the environment for it.
    unsafe { std::env::set_var("SLEAN_LOG", "heap-survivors=/dev/null") };
    const N: usize = 2 * 1024 * 1024;
    const KEEP_EVERY: usize = 64;
    let (to_main, from_worker) = std::sync::mpsc::channel::<(usize, Vec<usize>)>();
    let (to_worker, from_main) = std::sync::mpsc::channel::<()>();
    let worker = std::thread::spawn(move || {
        let blocks: Vec<usize> = (0..N)
            .map(|_| {
                // SAFETY: a fresh 32-byte block, its header written as a constructor object's.
                unsafe {
                    let o = alloc_small(32);
                    (o as *mut u8).write_bytes(0, 32);
                    lean_set_st_header(o, 7, 1);
                    o as usize
                }
            })
            .collect();
        to_main.send((0, Vec::new())).unwrap();
        from_main.recv().unwrap();
        let mut kept = Vec::new();
        for (i, &p) in blocks.iter().enumerate() {
            if i % KEEP_EVERY == 0 {
                kept.push(p);
            } else {
                // SAFETY: freed once, on the thread that allocated it.
                unsafe { free_small(p as *mut lean_object) };
            }
        }
        to_main.send((kept.len(), Vec::new())).unwrap();
        from_main.recv().unwrap();
        for p in kept {
            // SAFETY: freed once, on the thread that allocated it.
            unsafe { free_small(p as *mut lean_object) };
        }
    });
    from_worker.recv().unwrap();
    let full = heap_stats();
    assert!(
        full.survivors
            .iter()
            .all(|s| !s.kinds.iter().any(|k| k.0 == "ctor 7/1 st")),
        "a heap whose blocks are all live was listed: {full}"
    );
    to_worker.send(()).unwrap();
    let (kept, _) = from_worker.recv().unwrap();
    let sparse = heap_stats();
    let found: usize = sparse
        .survivors
        .iter()
        .flat_map(|s| s.kinds.iter())
        .filter(|k| k.0 == "ctor 7/1 st" && k.1 == 32)
        .map(|k| k.2)
        .sum();
    assert!(
        found >= kept && found <= kept + kept / 8,
        "{found} live `ctor 7/1 st` blocks counted for the {kept} kept: {sparse}"
    );
    // their pages are under an eighth live: the free bytes the kept objects keep resident there
    let kept_free: usize = sparse
        .survivors
        .iter()
        .flat_map(|s| s.kinds.iter())
        .filter(|k| k.0 == "ctor 7/1 st" && k.1 == 32)
        .map(|k| k.4)
        .sum();
    assert!(
        kept_free >= 48 << 20,
        "the kept objects keep {kept_free} free bytes in sparse pages: {sparse}"
    );
    to_worker.send(()).unwrap();
    worker.join().unwrap();
}
