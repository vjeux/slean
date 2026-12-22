//! A wholly free 2 MiB range of a segment goes back to the system after one purge delay, as one
//! call, while free pages sharing a range with live ones wait longer (spec 010 FR18). A binary of
//! its own: it measures the whole process.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(target_os = "linux", not(feature = "memcheck")))]

use slean_rt_core::alloc::{alloc_small, collect, free_small, purge_delay_ms};
use slean_rt_core::lean::lean_object;

/// The process's resident memory in bytes (`/proc/self/statm`'s second field, in 4 KiB pages).
fn resident() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").expect("/proc/self/statm");
    s.split_whitespace()
        .nth(1)
        .and_then(|f| f.parse::<usize>().ok())
        .expect("statm's resident field")
        * 4096
}

/// The segments' size and alignment (4 MiB), and their 2 MiB ranges.
const SEG: usize = 4 << 20;
const RANGE: usize = 2 << 20;

/// spec 010 FR18: a thread allocates 128 MiB of 64-byte blocks and frees those in the second
/// 2 MiB range of each segment, keeping the first ranges' (which hold the segments' headers) live.
/// After one purge delay its collection gives the wholly free ranges back, about half of what the
/// blocks made resident, and keeps nothing pending: the first ranges have no free page.
#[test]
fn whole_free_ranges_go_back_after_one_purge_delay() {
    // SAFETY: set before any thread of this binary reads the environment for it.
    unsafe { std::env::set_var("SLEAN_TUNE", "purge-delay-ms=200") };
    std::thread::spawn(|| {
        const N: usize = 2 * 1024 * 1024;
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
        let grown = resident() - base;
        assert!(grown >= 120 << 20, "the blocks made {grown} bytes resident");
        let (second, first): (Vec<usize>, Vec<usize>) =
            blocks.iter().partition(|&&p| p % SEG >= RANGE);
        drop(blocks);
        for &p in &second {
            // SAFETY: freed once, on the thread that allocated it.
            unsafe { free_small(p as *mut lean_object) };
        }
        assert!(collect(), "freed just now: kept for later");
        std::thread::sleep(std::time::Duration::from_millis(
            purge_delay_ms() as u64 + 200,
        ));
        assert!(!collect(), "no free page shares a range with live ones");
        let after = resident();
        let back = (base + grown).saturating_sub(after);
        assert!(
            back > grown / 3,
            "one purge delay gave back {} MiB of the {} MiB the blocks made resident",
            back >> 20,
            grown >> 20
        );
        for &p in &first {
            // SAFETY: freed once, on the thread that allocated it.
            unsafe { free_small(p as *mut lean_object) };
        }
    })
    .join()
    .unwrap();
}
