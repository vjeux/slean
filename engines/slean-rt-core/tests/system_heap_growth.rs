//! spec 010 FR119, FR38: which blocks the C library makes longer. A process of its own: `mallopt` sets what holds for all of it.
#![cfg(all(
    feature = "abi",
    target_os = "linux",
    target_env = "gnu",
    not(feature = "memcheck")
))]

use slean_rt_core::alloc::{MMAP_THRESHOLD_KIB, grown, tune_system_heap};
use slean_rt_core::lean::*;

/// spec 010 FR119: any large array in a program, whose threads have an arena each; and in slean's own process, whose threads share two, only one that has
/// pages of its own. The others' arena is locked while the C library copies.
#[test]
fn who_shares_an_arena_copies_by_himself() {
    // Whether an array of `mib` MiB gets twice as long where the C library has it, with all that's in it.
    let gets_longer = |mib: usize| {
        let n = mib << 20;
        // SAFETY: an array made here, whose one reference goes to the longer one, if there is one.
        unsafe {
            let a = lean_alloc_sarray(1, n, n);
            std::slice::from_raw_parts_mut(lean_sarray_cptr(a), n).fill(mib as u8);
            let longer = grown(a, lean_sarray_byte_size(a), 24 + 2 * n);
            let its = longer.unwrap_or(a);
            let bytes = std::slice::from_raw_parts(lean_sarray_cptr(its), n);
            assert!(bytes.iter().all(|b| *b == mib as u8));
            if longer.is_some() {
                (*lean_to_sarray(its)).m_capacity = 2 * n;
            }
            lean_dec(its);
            longer.is_some()
        }
    };
    assert_eq!([1, 3, 40].map(gets_longer), [true; 3]);
    tune_system_heap(MMAP_THRESHOLD_KIB);
    assert_eq!([1, 3, 40].map(gets_longer), [false, true, true]);
}
