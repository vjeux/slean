//! spec 010 FR38: the C library gives every block that its arenas have room for, also where its heap
//! cannot grow in place. Its own process: the test shapes the process's heap.
#![cfg(all(target_os = "linux", target_env = "gnu"))]

use slean_rt_core::alloc::{MMAP_THRESHOLD_KIB, tune_system_heap};

const MIB: usize = 1 << 20;

/// Maps a page `above` bytes over the heap's end, where an `.olean` file may lie whose address is there:
/// the heap does not grow past it.
fn wall(above: usize) {
    // SAFETY: `sbrk(0)` reads the heap's end. The page is mapped where nothing is
    // (`MAP_FIXED_NOREPLACE`), and nobody reads or writes it.
    let page = unsafe {
        let at = (libc::sbrk(0) as usize + above).next_multiple_of(4096);
        libc::mmap(
            at as *mut libc::c_void,
            4096,
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED_NOREPLACE,
            -1,
            0,
        )
    };
    assert_ne!(page, libc::MAP_FAILED, "a page above the heap");
}

/// Whether the C library gives a block of `size` bytes, which stays taken.
fn given(size: usize) -> bool {
    let mut block: Vec<u8> = Vec::new();
    let ok = block.try_reserve_exact(size).is_ok();
    std::mem::forget(block);
    ok
}

/// spec 010 FR38: a block that an arena serves is given where the heap has room for it but could not grow in place
/// before. glibc takes the space of such a block first, then frees what is left of the piece it leaves, and
/// that free trims the heap's top. A trim threshold below the block's size gives the block's own space back
/// there, before the block is cut from it, and `malloc` gives nothing with memory to spare.
#[test]
fn a_block_is_given_after_the_heap_could_not_grow_in_place() {
    tune_system_heap(MMAP_THRESHOLD_KIB);
    wall(7 * MIB / 4);
    // This thread's arena, the second of two, has no room for 1.5 MiB more, and a free piece at its end: glibc
    // gives a new part of it back at once, for the same reason, and asks the main arena, the heap's.
    for _ in 0..31 {
        assert!(given(2 * MIB), "this thread's arena holds up to 64 MiB");
    }
    assert!(given(MIB));
    drop(std::hint::black_box(vec![1u8; 256 << 10]));
    assert!(given(2 * MIB), "past the page, so in a mapping");
    assert!(given(3 * MIB / 2), "before the page, where the heap grows");
}
