//! A thread that is never idle gives its heap's free pages back once they stayed free past the purge
//! delay (spec 010 FR18): this binary allocates from slean-rt-core's heap explicitly (its global
//! allocator is the C library's) and reads the process's resident set. A binary of its own: it
//! measures the whole process. Not in a `memcheck` build, whose quarantine keeps freed blocks off
//! their pages.
#![cfg(all(target_os = "linux", not(feature = "memcheck")))]

use slean_rt_core::alloc::{after_declaration, alloc_small, free_small};
use slean_rt_core::lean::lean_object;

/// The process's resident memory in bytes (`/proc/self/statm`'s second field, in 4 KiB pages).
fn resident() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").expect("/proc/self/statm");
    let pages: usize = s
        .split_whitespace()
        .nth(1)
        .and_then(|f| f.parse().ok())
        .expect("statm's resident field");
    pages * 4096
}

/// spec 010 FR18: a thread that freed 128 MiB of small blocks but one per MiB and then keeps
/// working, a small declaration every 10 ms (a block or two allocated and freed, then
/// `after_declaration`, as the frontend does after each), never going idle, gives those pages back
/// within the purge delay and half a second: its sweeps come twice a second. Before, such a thread
/// kept them until it went idle, if ever (the positive control: on the code before, the resident set
/// stayed at its peak and the test failed).
#[test]
fn a_busy_thread_gives_free_pages_back() {
    // SAFETY: set before any thread of this binary reads the environment for it.
    unsafe { std::env::set_var("SLEAN_TUNE", "purge-delay-ms=200") };
    std::thread::spawn(|| {
        const N: usize = 2 * 1024 * 1024;
        const KEEP_EVERY: usize = 16 * 1024;
        let base = resident();
        let mut blocks: Vec<usize> = Vec::with_capacity(N);
        for _ in 0..N {
            // SAFETY: a fresh 64-byte block, written so that its page is resident.
            unsafe {
                let p = alloc_small(64) as *mut u8;
                p.write_bytes(1, 64);
                blocks.push(p as usize);
            }
        }
        let grown = resident() - base;
        assert!(grown >= 120 << 20, "the blocks made {grown} bytes resident");
        let kept: Vec<usize> = blocks.iter().copied().step_by(KEEP_EVERY).collect();
        for (i, &p) in blocks.iter().enumerate() {
            if i % KEEP_EVERY != 0 {
                // SAFETY: freed once, on the thread that allocated it.
                unsafe { free_small(p as *mut lean_object) };
            }
        }
        // the C library unmaps the 16 MiB vector, so only the heap's pages stay counted
        drop(blocks);
        let start = std::time::Instant::now();
        while start.elapsed() < std::time::Duration::from_millis(1200) {
            // SAFETY: a fresh block, freed once on this thread.
            unsafe { free_small(alloc_small(64)) };
            after_declaration();
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let after = resident();
        assert!(
            after < base + grown / 4,
            "a busy thread kept {} MiB of the {} MiB the blocks made resident",
            (after - base) >> 20,
            grown >> 20
        );
        for p in kept {
            // SAFETY: freed once, on the thread that allocated it.
            unsafe { free_small(p as *mut lean_object) };
        }
    })
    .join()
    .unwrap();
}
