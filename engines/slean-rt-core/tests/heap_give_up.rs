//! An idle heap gives its segments up, and the next thread to need a page takes them (spec 010
//! FR54): this binary allocates from slean-rt-core's heap explicitly (its global allocator is the
//! C library's). A binary of its own: it counts the process's segments.

use slean_rt_core::alloc::{alloc_small, free_small, give_up_segments, heap_stats, segment_count};
use slean_rt_core::lean::lean_object;

const SEG: usize = 4 << 20;

/// 64 MiB of 32-byte blocks allocated on a thread, one in 64 kept (sparse pages, as the long-lived
/// results of a version's elaboration leave them), the rest freed; the kept blocks' addresses.
fn sparse_heap() -> Vec<usize> {
    let all: Vec<usize> = (0..(64 << 20) / 32)
        // SAFETY: a fresh block of 32 bytes, written once.
        .map(|_| unsafe {
            let p = alloc_small(32) as *mut u8;
            p.write_bytes(0x11, 32);
            p as usize
        })
        .collect();
    let mut kept = Vec::new();
    for (i, p) in all.into_iter().enumerate() {
        if i % 64 == 0 {
            kept.push(p);
        } else {
            // SAFETY: freed once, by the thread that allocated it.
            unsafe { free_small(p as *mut lean_object) };
        }
    }
    kept
}

/// spec 010 FR54: a thread that gave its heap's segments up (a task manager worker collecting
/// between requests) leaves them to the next thread that needs a page: that thread's blocks come
/// from the sparse pages of the segments given up, and no segment is mapped, where without giving
/// up (the positive control) the second thread maps its own.
#[test]
#[cfg_attr(feature = "memcheck", ignore = "quarantined blocks are not reused")]
fn a_thread_takes_the_segments_an_idle_heap_gave_up() {
    for give_up in [false, true] {
        // the first thread stays (an idle worker): an exiting thread's heap goes whole to the next
        // new thread instead (`abandon_heap`)
        let (ready_tx, ready_rx) = std::sync::mpsc::channel();
        let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
        let idle = std::thread::spawn(move || {
            let kept = sparse_heap();
            let segs: std::collections::HashSet<usize> =
                kept.iter().map(|p| p & !(SEG - 1)).collect();
            if give_up {
                give_up_segments();
            }
            ready_tx.send((kept, segs)).unwrap();
            done_rx.recv().unwrap();
        });
        let (kept, segs_a) = ready_rx.recv().unwrap();
        if give_up {
            let s = heap_stats();
            assert!(
                s.orphaned.segments > 0 && s.orphaned.live >= kept.len() * 32,
                "the segments given up hold the kept blocks:\n{s}"
            );
        }
        let before = segment_count();
        // 16 MiB of 32-byte blocks on another thread: room the sparse pages have (63 in 64 free)
        let (inside, total) = std::thread::spawn(move || {
            let mut inside = 0;
            let mut blocks = Vec::new();
            for _ in 0..(16 << 20) / 32 {
                // SAFETY: a fresh block of 32 bytes, written once.
                let p = unsafe { alloc_small(32) } as usize;
                unsafe { (p as *mut u8).write_bytes(0x22, 32) };
                inside += usize::from(segs_a.contains(&(p & !(SEG - 1))));
                blocks.push(p);
            }
            let total = blocks.len();
            for p in blocks {
                // SAFETY: freed once, by the thread that allocated it.
                unsafe { free_small(p as *mut lean_object) };
            }
            (inside, total)
        })
        .join()
        .unwrap();
        let grew = segment_count() - before;
        done_tx.send(()).unwrap();
        idle.join().unwrap();
        if give_up {
            assert_eq!(inside, total, "every block came from the segments given up");
            assert_eq!(grew, 0, "no segment was mapped");
        } else {
            assert_eq!(
                inside, 0,
                "without giving up, none came from the other heap's segments"
            );
            assert!(
                grew >= 4,
                "without giving up, the thread mapped its own segments: {grew}"
            );
        }
        for p in kept {
            // SAFETY: the kept blocks, each freed once (by another thread than their allocator's).
            unsafe {
                assert_eq!(*(p as *const u8), 0x11, "a kept block is intact");
                free_small(p as *mut lean_object);
            }
        }
    }

    // A thread allocating blocks of another size takes no segment given up whose pages are all
    // assigned to the first size: they stay for a thread of that size.
    let (ready_tx, ready_rx) = std::sync::mpsc::channel();
    let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
    let idle = std::thread::spawn(move || {
        let kept = sparse_heap();
        give_up_segments();
        ready_tx.send(kept).unwrap();
        done_rx.recv().unwrap();
    });
    let kept = ready_rx.recv().unwrap();
    let given_up = heap_stats().orphaned.segments;
    let other = |size: usize, n: usize| {
        std::thread::spawn(move || {
            let blocks: Vec<usize> = (0..n)
                // SAFETY: a fresh block of `size` bytes.
                .map(|_| unsafe { alloc_small(size) } as usize)
                .collect();
            for p in blocks {
                // SAFETY: freed once, by the thread that allocated it.
                unsafe { free_small(p as *mut lean_object) };
            }
        })
        .join()
        .unwrap();
    };
    other(256, (16 << 20) / 256);
    let left = heap_stats().orphaned.segments;
    assert!(
        left + 1 >= given_up,
        "a thread of 256-byte blocks took at most the one segment given up with free pages: {left} of {given_up} left"
    );
    other(32, (16 << 20) / 32);
    let s = heap_stats();
    assert!(
        s.orphaned.segments < left,
        "a thread of 32-byte blocks took segments given up:\n{s}"
    );
    done_tx.send(()).unwrap();
    idle.join().unwrap();
    for p in kept {
        // SAFETY: the kept blocks, each freed once.
        unsafe { free_small(p as *mut lean_object) };
    }
}
