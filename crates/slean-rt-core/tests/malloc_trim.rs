//! spec 010 FR19: `task::collect_all` gives the C library's free heap memory back to the system.
//! glibc keeps what is freed into a thread's arena, after the thread exits too, wherever live
//! blocks sit after the free ones; slean-rt's own heap holds only Lean's small objects, so
//! without the trim a long-lived process kept the peak of every thread's Rust allocations.

use std::ffi::c_void;

/// The process's resident memory in bytes (`/proc/self/statm`'s second field, in 4 KiB pages).
fn resident() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").expect("/proc/self/statm");
    s.split_whitespace()
        .nth(1)
        .and_then(|f| f.parse::<usize>().ok())
        .expect("statm's resident field")
        * 4096
}

const THREADS: usize = 8;
const BLOCKS: usize = 1000;
const BIG: usize = 48 << 10;

/// spec 010 FR19: 8 threads each take 1,000 blocks of 48 KiB from glibc, each followed by a small
/// block they keep, write them and free the big ones: 375 MiB of free pages between live blocks,
/// in arenas whose threads have exited, stay resident until `collect_all` trims the C library's
/// heap.
#[test]
fn collect_all_gives_the_c_librarys_free_memory_back() {
    if !cfg!(all(target_os = "linux", target_env = "gnu")) {
        return;
    }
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
    let before = resident();
    // the positive control: the freed blocks are still resident before the trim
    assert!(before > freed / 2, "{before} resident, {freed} freed");
    slean_rt_core::task::collect_all();
    let after = resident();
    assert!(
        before.saturating_sub(after) > freed / 2,
        "{before} -> {after} resident after collect_all ({freed} freed)"
    );
    for p in kept.into_iter().flatten() {
        // SAFETY: each block taken above, freed once.
        unsafe { libc::free(p as *mut c_void) };
    }
}
