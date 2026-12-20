//! spec 042 FR8: the language server's session server maps each block of 256 KiB or more apart.
//! Its own process: `mallopt` sets process-wide state. The test binary's Rust allocator is glibc's
//! `malloc`, so its buffers show where glibc puts large blocks.
#![cfg(all(target_os = "linux", target_env = "gnu"))]

use slean_rt_core::alloc::{LANGUAGE_SERVER_MMAP_THRESHOLD_KIB, heap_stats, tune_system_heap};

fn mmapped() -> usize {
    heap_stats().malloc.expect("glibc's mallinfo2").mmapped
}

/// spec 042 FR8: with the language server's session server's threshold, a 512 KiB block is mapped
/// on its own and unmapped when it is freed, so that what a version's elaboration freed goes back
/// to the system; a 64 KiB block still comes from an arena (positive control).
#[test]
fn blocks_of_256_kib_are_mapped_apart_in_the_language_servers_session_server() {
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
    tune_system_heap(LANGUAGE_SERVER_MMAP_THRESHOLD_KIB);
    let before = mmapped();
    let small = std::hint::black_box(vec![1u8; 64 << 10]);
    assert_eq!(
        mmapped(),
        before,
        "a 64 KiB block comes from an arena, not a mapping of its own"
    );
    drop(small);
    let block = std::hint::black_box(vec![2u8; 512 << 10]);
    let during = mmapped();
    assert!(
        during >= before + (512 << 10),
        "a 512 KiB block is mapped on its own ({before} -> {during} bytes mapped)"
    );
    drop(block);
    assert!(
        mmapped() < during,
        "and its mapping goes back when it is freed"
    );
}
