//! `RustAlloc::alloc_zeroed` leaves a large block's untouched pages out of the resident set
//! (spec 010 FR23): this binary's Rust allocations come from the runtime's allocator, as slean's do.
//! Not in a `memcheck` build, which clears every zeroed block itself (its blocks are the
//! checker's, never `calloc`'s).
#![cfg(all(feature = "abi", not(feature = "memcheck")))]

#[global_allocator]
static GLOBAL: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;

/// The process's resident memory in bytes (`/proc/self/statm`).
fn rss() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").unwrap_or_default();
    s.split_whitespace()
        .nth(1)
        .and_then(|p| p.parse::<usize>().ok())
        .unwrap_or(0)
        * 4096
}

/// spec 010 FR23: a 512 MiB zeroed vector costs no resident memory until it is written: the
/// default `alloc_zeroed` (an `alloc` plus a memset) made all of it resident at once, which a
/// store's zeroed chunk tables paid per fast-kernel thread. Pages it writes become resident; its
/// bytes read zero; and a small zeroed block reused from the runtime's heap is cleared.
#[test]
fn zeroed_blocks_stay_out_of_the_resident_set_until_written() {
    let before = rss();
    let mut v = vec![0u8; 512 << 20];
    let grown = rss().saturating_sub(before);
    assert!(
        grown < 64 << 20,
        "a 512 MiB zeroed vector made {grown} bytes resident"
    );
    for i in (0..v.len()).step_by(1 << 20) {
        assert_eq!(v[i], 0);
        v[i] = 1;
    }
    assert_eq!(v.iter().step_by(1 << 20).filter(|&&b| b == 1).count(), 512);
    drop(v);
    // a block of the runtime's heap, written, freed and handed out again zeroed
    let small = std::alloc::Layout::from_size_align(256, 8).unwrap();
    // SAFETY: blocks of `small`'s layout, written within their size and freed once.
    unsafe {
        let p = std::alloc::alloc(small);
        std::ptr::write_bytes(p, 0xff, 256);
        std::alloc::dealloc(p, small);
        let q = std::alloc::alloc_zeroed(small);
        assert!(std::slice::from_raw_parts(q, 256).iter().all(|&b| b == 0));
        std::alloc::dealloc(q, small);
    }
}
