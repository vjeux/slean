//! spec 010 FR19: `task::collect_all` gives the C library's free heap memory back to the system (glibc's, and macOS').
//! glibc keeps what is freed into a thread's arena, after the thread exits too, wherever live
//! blocks sit after the free ones; slean-rt's own heap holds only Lean's small objects, so
//! without the trim a long-lived process kept the peak of every thread's Rust allocations.

use slean_test_env::in_memory;
use std::ffi::c_void;

const THREADS: usize = 8;
const BLOCKS: usize = 1000;
const BIG: usize = 48 << 10;

/// spec 010 FR19: 8 threads each take 1,000 blocks of 48 KiB from glibc, each followed by a small
/// block they keep, write them and free the big ones: 375 MiB of free pages between live blocks,
/// in arenas whose threads have exited, stay resident until `collect_all` trims the C library's
/// heap. Then no more than a quarter of that is left (glibc gives back 11 of a block's 12 pages).
#[test]
fn collect_all_gives_the_c_librarys_free_memory_back() {
    // (wine's heap keeps it, and nobody has asked Windows' own yet)
    if cfg!(any(windows, target_env = "musl")) {
        return;
    }
    let at_first = in_memory();
    let kept: Vec<Vec<usize>> = (0..THREADS)
        .map(|_| {
            std::thread::spawn(|| {
                let mut big = Vec::with_capacity(BLOCKS);
                let mut kept = Vec::with_capacity(BLOCKS);
                for _ in 0..BLOCKS {
                    // SAFETY: fresh blocks from the C library, written within their size.
                    unsafe {
                        let p = libc::malloc(BIG) as *mut u8;
                        assert!(!p.is_null());
                        std::ptr::write_bytes(p, 1, BIG);
                        big.push(p as usize);
                        kept.push(libc::malloc(64) as usize);
                    }
                }
                for p in big {
                    // SAFETY: each block taken above, freed once.
                    unsafe { libc::free(p as *mut c_void) };
                }
                kept
            })
        })
        .collect::<Vec<_>>()
        .into_iter()
        .map(|h| h.join().unwrap())
        .collect();
    let freed = THREADS * BLOCKS * BIG;
    let more = || in_memory().saturating_sub(at_first);
    let before = more();
    // the positive control: the freed blocks are still resident before the trim. (macOS 15 has taken them by itself then, in three runs of five: 4 MiB were left.)
    let still_there = before > freed / 2 || cfg!(target_os = "macos");
    assert!(still_there, "{before} resident, {freed} freed");
    slean_rt_core::task::collect_all();
    let after = more();
    assert!(
        after < freed / 4,
        "{at_first}: {before} -> {after} resident after collect_all ({freed} freed)"
    );
    for p in kept.into_iter().flatten() {
        // SAFETY: each block taken above, freed once.
        unsafe { libc::free(p as *mut c_void) };
    }
}
