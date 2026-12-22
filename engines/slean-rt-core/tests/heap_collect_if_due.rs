//! A thread that waits in a loop gives its heap's free pages back once a sweep is due (spec 010
//! FR18): this binary allocates from slean-rt-core's heap explicitly (its global allocator is the
//! C library's) and reads the process's resident set. A binary of its own: it measures the whole
//! process. Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(target_os = "linux", not(feature = "memcheck")))]

use slean_rt_core::alloc::{alloc_small, collect_if_due, free_small, purge_delay_ms};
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

/// spec 010 FR18: a thread that freed 128 MiB of small blocks but one per 4 MiB (so that most
/// segments stay, partly used) keeps that memory when it calls `collect_if_due` before a second
/// has passed since its heap's last sweep (the positive control: nothing is swept), and gives it
/// back when it calls it after the second and the purge delays, as Lake's build monitor does
/// between its checks: without it, Lake's main thread kept the free pages its lakefile's import
/// left for a whole build.
#[test]
fn collect_if_due_gives_free_pages_back_once_due() {
    // SAFETY: set before any thread of this binary reads the environment for it.
    unsafe { std::env::set_var("SLEAN_TUNE", "purge-delay-ms=200") };
    std::thread::spawn(|| {
        const N: usize = 2 * 1024 * 1024;
        const KEEP_EVERY: usize = 64 * 1024;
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
        collect_if_due();
        let kept_now = resident();
        assert!(
            kept_now > base + grown * 3 / 4,
            "a sweep ran before it was due ({} MiB of {} MiB left)",
            (kept_now - base) >> 20,
            grown >> 20
        );
        // past the second between sweeps, and past the fragment delays of the partly used ranges
        std::thread::sleep(std::time::Duration::from_millis(
            1100 + 6 * purge_delay_ms() as u64,
        ));
        collect_if_due();
        let after = resident();
        assert!(
            after < base + grown / 4,
            "collect_if_due once due left {} MiB of the {} MiB the blocks made resident",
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
