//! `task::collect_all` gives every free page's memory back at once (spec 010 FR18): this binary
//! allocates from slean-rt-core's heap explicitly (its global allocator is the C library's) and
//! reads the process's resident set. A binary of its own: it measures the whole process.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{alloc_small, free_small, purge_delay_ms};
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

/// spec 010 FR18: 256 MiB of blocks allocated and freed on this thread go back to the system as
/// soon as `collect_all` runs, well within the purge delay (an idle worker's collect keeps memory
/// freed more recently than the delay resident: a language server's file worker kept 46 MiB of
/// free pages across 16 edits of a Mathlib file, `collect_all` running after each version).
#[test]
fn collect_all_gives_free_pages_back_at_once() {
    let delay = purge_delay_ms();
    let base = resident();
    let blocks: Vec<usize> = (0..(256 << 20) / 512)
        .map(|_| {
            // SAFETY: a fresh block of 512 bytes, written once so that its page is resident.
            unsafe {
                let p = alloc_small(512) as *mut u8;
                p.write_bytes(0x5a, 512);
                p as usize
            }
        })
        .collect();
    let full = resident();
    assert!(
        full > base + (200 << 20),
        "the blocks are resident: {full} over {base}"
    );
    let t0 = std::time::Instant::now();
    for p in blocks {
        // SAFETY: freed once, by the thread that allocated it.
        unsafe { free_small(p as *mut lean_object) };
    }
    slean_rt_core::task::collect_all();
    let after = resident();
    assert!(
        t0.elapsed() < std::time::Duration::from_millis(delay as u64),
        "measured within the purge delay ({delay} ms)"
    );
    assert!(
        after < base + (32 << 20),
        "collect_all left {} MiB of the 256 resident",
        (after.saturating_sub(base)) >> 20
    );
}
