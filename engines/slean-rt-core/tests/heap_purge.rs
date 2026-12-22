//! Idle heaps give their free pages' memory back to the system (spec 010 FR18): this binary
//! allocates from slean-rt-core's heap explicitly (its global allocator is the C library's) and
//! reads the process's resident set. A binary of its own: it measures the whole process.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(target_os = "linux", not(feature = "memcheck")))]

use slean_rt_core::alloc::{FRAGMENT_DELAYS, alloc_small, collect, free_small, purge_delay_ms};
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

/// A purge delay short enough for a test (`SLEAN_TUNE=purge-delay-ms`, read at the first purge).
fn short_purge_delay() {
    // SAFETY: set before any thread of this binary reads the environment for it.
    unsafe { std::env::set_var("SLEAN_TUNE", "purge-delay-ms=200") };
}

fn after_the_purge_delay() {
    std::thread::sleep(std::time::Duration::from_millis(
        purge_delay_ms() as u64 + 200,
    ));
}

/// Past the delay after which free pages sharing a 2 MiB range with live ones go back too.
fn after_the_fragment_delay() {
    std::thread::sleep(std::time::Duration::from_millis(
        (purge_delay_ms() * FRAGMENT_DELAYS) as u64 + 200,
    ));
}

/// spec 010 FR18: a thread that allocated 128 MiB of small blocks and freed them keeps that memory
/// when it collects at once (a daemon's next request reuses it) and gives it back to the system
/// when it collects later, as an idle worker does: first the free pages of segments that keep one
/// live block per MiB of blocks (15 of every 16 pages free, every 2 MiB range partly used), which go
/// back only after `FRAGMENT_DELAYS` purge delays (not after one), then the whole empty segments
/// once those go too. The positive control, `collect` without purging: the resident set
/// stayed at its peak.
#[test]
fn idle_heaps_give_free_pages_back() {
    short_purge_delay();
    std::thread::spawn(|| {
        // 64-byte blocks: 128 MiB of them, one kept per 16,384 (per MiB)
        const N: usize = 2 * 1024 * 1024;
        const KEEP_EVERY: usize = 16 * 1024;
        let mut blocks: Vec<usize> = Vec::with_capacity(N);
        let base = resident();
        for _ in 0..N {
            // SAFETY: a fresh 64-byte block, written so that its page is resident.
            unsafe {
                let p = alloc_small(64) as *mut u8;
                p.write_bytes(1, 64);
                blocks.push(p as usize);
            }
        }
        let peak = resident();
        let grown = peak - base;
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
        assert!(collect(), "freed just now: kept for later");
        let kept_now = resident();
        assert!(
            kept_now > base + grown / 2,
            "pages freed just now went back ({} MiB of {} MiB left)",
            (kept_now - base) >> 20,
            grown >> 20
        );
        after_the_purge_delay();
        assert!(collect(), "partly used ranges: kept for the fragment delay");
        let kept_later = resident();
        assert!(
            kept_later > base + grown / 2,
            "free pages of partly used ranges went back after one purge delay ({} MiB of {} MiB left)",
            (kept_later - base) >> 20,
            grown >> 20
        );
        after_the_fragment_delay();
        assert!(!collect(), "nothing younger than the delay is left");
        let partly = resident();
        assert!(
            partly < base + grown / 4,
            "with one block live per MiB, collect left {} MiB of the {} MiB the blocks made resident",
            (partly - base) >> 20,
            grown >> 20
        );
        for &p in &kept {
            // SAFETY: freed once, on the thread that allocated it.
            unsafe { free_small(p as *mut lean_object) };
        }
        collect();
        after_the_purge_delay();
        collect();
        let after = resident();
        assert!(
            after < base + grown / 16,
            "with every block freed, collect left {} MiB of the {} MiB the blocks made resident",
            (after - base) >> 20,
            grown >> 20
        );
    })
    .join()
    .unwrap();
}
