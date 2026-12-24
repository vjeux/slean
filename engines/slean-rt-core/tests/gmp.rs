//! `lean_gmp.h`'s two functions (spec 010 FR76), by which C code that computes with GMP makes big
//! numbers of Lean's and reads them: over an `mpz_t` laid out here, as GMP lays it out.
#![cfg(feature = "abi")]

use core::ffi::{c_int, c_void};
use slean_rt_core::lean::mpz_limbs;
use slean_rt_core::lean::*;
use slean_rt_core::nat::{lean_alloc_mpz, lean_extract_mpz_value, mpz_is_neg};

/// GMP's `__mpz_struct`.
#[repr(C)]
struct Mpz {
    alloc: c_int,
    size: c_int,
    limbs: *mut u64,
}

/// spec 010 FR76: a number goes from an `mpz_t` to Lean and back unchanged, its sign and every limb,
/// and Lean's own copy is not the `mpz_t`'s; an `mpz_t` without a block of its own (`mpz_init`'s) gets
/// one, one too small grows, one large enough is kept.
#[test]
fn numbers_cross_to_gmp_and_back() {
    let mut dummy = 0u64;
    for (limbs, neg) in [
        (vec![0, 1], false),
        (vec![u64::MAX, u64::MAX, 7], true),
        ((1..=1000).collect::<Vec<u64>>(), true),
        (vec![5], true),
    ] {
        let mut own = limbs.clone();
        let len = limbs.len() as c_int;
        let v = Mpz {
            alloc: len,
            size: if neg { -len } else { len },
            limbs: own.as_mut_ptr(),
        };
        // SAFETY: `v` is an `mpz_t` over `own`, `w` one without a block, then with its own; the
        // objects are made and released here.
        unsafe {
            let o = lean_alloc_mpz((&raw const v).cast());
            assert!(!lean_is_scalar(o));
            assert_eq!((mpz_limbs(o), mpz_is_neg(o)), (&limbs[..], neg));
            own.fill(99);
            assert_eq!(mpz_limbs(o), &limbs[..], "a copy");
            let mut w = Mpz {
                alloc: 0,
                size: 0,
                limbs: &mut dummy,
            };
            for _ in 0..2 {
                lean_extract_mpz_value(o, (&raw mut w).cast());
                assert_eq!((w.alloc, w.size), (len, if neg { -len } else { len }));
                let got = core::slice::from_raw_parts(w.limbs, limbs.len());
                assert_eq!(got, &limbs[..]);
                assert_eq!(mpz_limbs(o), &limbs[..], "the object is only read");
            }
            // a longer number in the same `mpz_t`, then a shorter one, which keeps the block
            let big = Mpz {
                alloc: 2000,
                size: 2000,
                limbs: vec![3u64; 2000].leak().as_mut_ptr(),
            };
            let p = lean_alloc_mpz((&raw const big).cast());
            lean_extract_mpz_value(p, (&raw mut w).cast());
            assert_eq!((w.alloc, w.size), (2000, 2000));
            assert_eq!(*w.limbs.add(1999), 3);
            let block = w.limbs;
            lean_extract_mpz_value(o, (&raw mut w).cast());
            assert_eq!(
                (w.alloc, w.size.unsigned_abs(), w.limbs),
                (2000, len as u32, block)
            );
            libc::free(w.limbs as *mut c_void);
            lean_dec(o);
            lean_dec(p);
        }
    }
    assert_eq!(dummy, 0, "GMP's shared empty limb is never written");
}
