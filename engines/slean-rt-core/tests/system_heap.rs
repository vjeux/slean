//! spec 010 FR38: slean's processes fix glibc's mmap and trim thresholds. Its own process:
//! `mallopt` sets process-wide state. The test binary's Rust allocator is glibc's `malloc`, so its
//! buffers show where glibc puts large blocks.
#![cfg(all(target_os = "linux", target_env = "gnu"))]

use slean_rt_core::alloc::{MMAP_THRESHOLD_KIB, heap_stats, tune_system_heap};

fn mmapped() -> usize {
    heap_stats().malloc.expect("glibc's mallinfo2").mmapped
}

/// spec 010 FR38: after `tune_system_heap`, a block of up to 2 MiB comes from an arena, which keeps it for whoever
/// asks next (glibc's starting threshold of 128 KiB would have mapped it on its own and unmapped it on free: in a
/// process with many threads, each unmapping interrupts every CPU that runs one of them); and a longer one is mapped
/// on its own and unmapped when it is freed.
#[test]
fn blocks_above_a_huge_page_have_pages_of_their_own_after_tuning() {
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
    tune_system_heap(MMAP_THRESHOLD_KIB);
    let before = mmapped();
    for size in [1 << 20, 2 << 20] {
        let block = std::hint::black_box(vec![1u8; size]);
        assert_eq!(
            mmapped(),
            before,
            "a block of {size} bytes comes from an arena, not a mapping of its own"
        );
        drop(block);
    }
    for size in [3 << 20, 8 << 20, 40 << 20] {
        let large = std::hint::black_box(vec![2u8; size]);
        let during = mmapped();
        assert!(
            during >= before + size,
            "a block of {size} bytes is mapped on its own ({before} -> {during} bytes mapped)"
        );
        drop(large);
        assert_eq!(
            mmapped(),
            before,
            "and its mapping goes back when it is freed"
        );
    }
}
