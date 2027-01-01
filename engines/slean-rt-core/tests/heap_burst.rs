//! A declaration that grew its thread's heap by a burst gives the burst's memory back as soon as
//! it ends (spec 010 FR31): this binary allocates from slean-rt-core's heap explicitly (its global
//! allocator is the C library's) and reads the process's resident set. A binary of its own: it
//! measures the whole process.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{after_declaration, alloc_small, free_small, pool_reserve_segments};
use slean_test_env::in_memory;

/// Allocates `mib` MiB of 64-byte blocks, each written so that its page is resident, then frees
/// them all. `list` has room for them.
fn burst(list: &mut [usize], mib: usize) {
    let blocks = &mut list[..mib * 1024 * 1024 / 64];
    for place in &mut *blocks {
        // SAFETY: a fresh 64-byte block, written so that its page is resident.
        unsafe {
            let p = alloc_small(64) as *mut u8;
            p.write_bytes(1, 64);
            *place = p as usize;
        }
    }
    for &mut p in blocks {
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
        // (it's there, each page of it, from before the first look to behind the last one: macOS 26 keeps what's freed of the C library's)
        let mut list = vec![1; (256 << 20) / 64];
        // a small declaration: 8 MiB, under the 16 MiB burst size
        let base = in_memory();
        burst(&mut list, 8);
        after_declaration();
        let small = in_memory().saturating_sub(base);
        assert!(
            small >= 4 << 20,
            "a small declaration's freed memory stays resident: {} MiB",
            small >> 20
        );
        // a burst: 256 MiB
        let base = in_memory();
        burst(&mut list, 256);
        let peak = in_memory().saturating_sub(base);
        assert!(
            peak >= 200 << 20,
            "the burst was resident: {} MiB",
            peak >> 20
        );
        after_declaration();
        let after = in_memory().saturating_sub(base);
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
