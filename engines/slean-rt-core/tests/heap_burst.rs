//! A declaration that grew its thread's heap by a burst gives the burst's memory back as soon as
//! it ends (spec 010 FR31): this binary allocates from slean-rt-core's heap explicitly (its global
//! allocator is the C library's) and reads the process's resident set. A binary of its own: it
//! measures the whole process.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(target_os = "linux", not(feature = "memcheck")))]

use slean_rt_core::alloc::{after_declaration, alloc_small, free_small, pool_reserve_segments};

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

/// Allocates `mib` MiB of 64-byte blocks, each written so that its page is resident, then frees
/// them all.
fn burst(mib: usize) {
    let n = mib * 1024 * 1024 / 64;
    let mut blocks: Vec<usize> = Vec::with_capacity(n);
    for _ in 0..n {
        // SAFETY: a fresh 64-byte block, written so that its page is resident.
        unsafe {
            let p = alloc_small(64) as *mut u8;
            p.write_bytes(1, 64);
            blocks.push(p as usize);
        }
    }
    for p in blocks {
        // SAFETY: allocated above, freed once.
        unsafe { free_small(p as *mut slean_rt_core::lean::lean_object) };
    }
}

/// spec 010 FR31: after a 256 MiB burst, `after_declaration` leaves at most the pool's reserve
/// resident (64 MiB by default) instead of the burst; a small declaration, under the burst size,
/// gives nothing back (positive control: its freed memory stays resident, ready for the next one).
#[test]
fn a_bursts_memory_goes_back_after_its_declaration() {
    std::thread::spawn(|| {
        let reserve = pool_reserve_segments() * (4 << 20);
        // a small declaration: 8 MiB, under the 16 MiB burst size
        let base = resident();
        burst(8);
        after_declaration();
        let small = resident().saturating_sub(base);
        assert!(
            small >= 4 << 20,
            "a small declaration's freed memory stays resident: {} MiB",
            small >> 20
        );
        // a burst: 256 MiB
        let base = resident();
        burst(256);
        let peak = resident().saturating_sub(base);
        assert!(
            peak >= 200 << 20,
            "the burst was resident: {} MiB",
            peak >> 20
        );
        after_declaration();
        let after = resident().saturating_sub(base);
        assert!(
            after <= reserve + (16 << 20),
            "after the burst's declaration {} MiB stayed resident (reserve {} MiB)",
            after >> 20,
            reserve >> 20
        );
    })
    .join()
    .unwrap();
}
