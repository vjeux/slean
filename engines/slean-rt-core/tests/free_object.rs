//! spec 010 FR2: a big number given to `lean_free_object` (`lean.h`: it frees an object without looking at its fields; the JIT calls it for
//! `Instr::Del`, and C code may call it on any object) goes back where it came from: the heap's blocks up to 4 KiB, the C library's past them.

use slean_rt_core::lean::*;

/// spec 010 FR2: numbers of 2 to 2,000,000 limbs, freed by `lean_free_object` and by their last reference, twenty times each, so that a block given
/// back to the wrong place is taken again.
#[test]
fn a_big_number_is_freed_as_an_object() {
    for n in [2usize, 100, 508, 520, 5_000, 200_000, 2_000_000] {
        for round in 0..20u64 {
            let limbs = vec![round + 1; n];
            let o = slean_rt_core::nat::alloc_mpz(false, &limbs);
            // SAFETY: the test's own object, which nothing uses again.
            unsafe { lean_free_object(o) };
            let other = slean_rt_core::nat::alloc_mpz(false, &limbs);
            // SAFETY: as above; its one reference given back.
            unsafe { lean_dec(other) };
        }
    }
}
