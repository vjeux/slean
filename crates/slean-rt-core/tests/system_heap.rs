//! spec 010 FR38: slean's processes fix glibc's mmap threshold. Its own process: `mallopt` sets
//! process-wide state. The test binary's Rust allocator is glibc's `malloc`, so its buffers show
//! where glibc puts large blocks.
#![cfg(all(target_os = "linux", target_env = "gnu"))]

use slean_rt_core::alloc::{heap_stats, tune_system_heap};

fn mmapped() -> usize {
    heap_stats().malloc.expect("glibc's mallinfo2").mmapped
}

/// spec 010 FR38: after `tune_system_heap`, a 300 KiB block gets its own mapping even after a
/// 1 MiB block was freed (glibc's growing threshold would have risen to 1 MiB and served it from an
/// arena, where its memory stays once freed).
#[test]
fn large_blocks_get_their_own_mappings_after_tuning() {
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
    tune_system_heap();
    // a freed 1 MiB mapping: what raises glibc's dynamic threshold
    drop(std::hint::black_box(vec![1u8; 1 << 20]));
    let before = mmapped();
    let block = std::hint::black_box(vec![2u8; 300 << 10]);
    let during = mmapped();
    assert!(
        during >= before + (300 << 10),
        "a 300 KiB block is mapped on its own ({before} -> {during} bytes mapped)"
    );
    drop(block);
    assert!(
        mmapped() < during,
        "and its mapping goes back when it is freed"
    );
}
