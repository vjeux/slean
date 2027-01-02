//! spec 010 FR119, FR131: which blocks get longer with all that's in them, before the C library's heap is set as slean's own processes set it, and after that. A process of its own: `mallopt` sets what holds for all of it.
#![cfg(all(
    feature = "abi",
    target_os = "linux",
    target_env = "gnu",
    not(feature = "memcheck")
))]

use slean_rt_core::alloc::{MMAP_THRESHOLD_KIB, grown, tune_system_heap};
use slean_rt_core::lean::*;

/// spec 010 FR119, FR131: an array of up to 2 MiB gets longer where it lies, if what's behind it is free, and else, or if it gets longer than that, it's copied; one of more goes on in the C library's block, which has pages of
/// its own.
#[test]
fn an_array_gets_longer_where_it_lies_or_with_its_pages() {
    // Whether an array of `kib` KiB gets twice as long without a copy of slean's, with all that's in it.
    let gets_longer = |kib: usize| {
        let n = kib << 10;
        // SAFETY: an array made here, whose one reference goes to the longer one, if there is one.
        unsafe {
            let a = lean_alloc_sarray(1, n, n);
            std::slice::from_raw_parts_mut(lean_sarray_cptr(a), n).fill(kib as u8 | 1);
            let longer = grown(a, lean_sarray_byte_size(a), 24 + 2 * n);
            let its = longer.unwrap_or(a);
            let bytes = std::slice::from_raw_parts_mut(lean_sarray_cptr(its), n);
            assert!(bytes.iter().all(|b| *b == kib as u8 | 1));
            if longer.is_some() {
                (*lean_to_sarray(its)).m_capacity = 2 * n;
                lean_sarray_cptr(its).add(n).write_bytes(1, n);
            }
            lean_dec(its);
            longer.is_some()
        }
    };
    let sizes = [40, 500, 1023, 1024, 3 << 10, 40 << 10];
    let longer = [true, true, true, false, true, true];
    assert_eq!(sizes.map(gets_longer), longer);
    tune_system_heap(MMAP_THRESHOLD_KIB);
    assert_eq!(sizes.map(gets_longer), longer);
    // (and with another one right behind it)
    // SAFETY: arrays made here, each with one reference.
    unsafe {
        let [a, b] = [(); 2].map(|()| lean_alloc_sarray(1, 0, 100 << 10));
        let between = b.addr() - a.addr();
        assert!((128 << 10..130 << 10).contains(&between), "side by side");
        let had = lean_sarray_byte_size(a);
        assert!(grown(a, had, had + (64 << 10)).is_none());
        lean_dec(b);
        assert_eq!(grown(a, had, had + (64 << 10)), Some(a));
        (*lean_to_sarray(a)).m_capacity += 64 << 10;
        lean_dec(a);
    }
}
