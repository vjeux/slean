//! spec 010 FR38: the kernel checker's runs keep glibc's growing thresholds. Its own process:
//! `mallopt` sets process-wide state. The test binary's Rust allocator is glibc's `malloc`, so its
//! buffers show where glibc puts large blocks.
#![cfg(all(target_os = "linux", target_env = "gnu"))]

use slean_rt_core::alloc::{CHECKER_MMAP_THRESHOLD_KIB, heap_stats, tune_system_heap};

fn mmapped() -> usize {
    heap_stats().malloc.expect("glibc's mallinfo2").mmapped
}

/// spec 010 FR38: tuned for the kernel checker, glibc's thresholds stay its own, growing ones: an
/// 8 MiB block is mapped on its own at first (the starting threshold is 128 KiB), and once a
/// mapped block is freed glibc raises its threshold to that block's size, so that the next block
/// of that size comes from an arena (the driver's tuning fixes the threshold at 32 MiB from the
/// start, and a fixed trim threshold would stop the threshold growing).
#[test]
fn the_checkers_tuning_keeps_glibcs_growing_thresholds() {
    for k in [
        "GLIBC_TUNABLES",
        "MALLOC_MMAP_THRESHOLD_",
        "MALLOC_ARENA_MAX",
        "MALLOC_TRIM_THRESHOLD_",
    ] {
        assert!(
            std::env::var_os(k).is_none(),
            "{k} is set: glibc's own setting wins"
        );
    }
    tune_system_heap(CHECKER_MMAP_THRESHOLD_KIB);
    let before = mmapped();
    let block = std::hint::black_box(vec![1u8; 8 << 20]);
    assert!(
        mmapped() >= before + (8 << 20),
        "an 8 MiB block is mapped on its own at first"
    );
    drop(block);
    let again = mmapped();
    let next = std::hint::black_box(vec![2u8; 8 << 20]);
    assert_eq!(
        mmapped(),
        again,
        "once one was freed, the next 8 MiB block comes from an arena"
    );
    drop(next);
}
