//! slean-rt's `Nat` functions where a machine word overflows, against slean-rt-core's limb arithmetic
//! (`Big`), which nat_as_stock.rs and tests/lean/adversarial/ir/nat_boundaries.lean compare with stock Lean's.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::{Int, Nat};
use slean_rt::nat as n;
use slean_rt_core::nat::Big;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
}

fn nat_big(a: &Nat) -> Big {
    match a.limbs() {
        Some(l) => Big {
            neg: false,
            mag: l.to_vec(),
        },
        None => Big::from_u64(a.to_small().expect("boxed") as u64),
    }
}

/// spec 010 FR2: products of two words that overflow one.
#[test]
fn overflow_mul_matches_big() {
    for (a, b) in [
        (usize::MAX, usize::MAX),
        (1 << 63, 2),
        (3, 1 << 62),
        (0, usize::MAX),
    ] {
        let want = Big::from_u64(a as u64).mul(&Big::from_u64(b as u64));
        assert!(nat_big(&n::overflow_mul(a, b)) == want, "{a} {b}");
    }
}

/// spec 010 FR2: an `Int` cast to `Nat` (`unsafeCast`, as Lean's tests/lake/tests/challenge-olean-issue
/// stores one in an .olean) keeps its sign, and `UIntN.ofNat` reads the signed value as Lean's
/// `mpz::smod64` does: −2³² gives 2⁶⁴ − 2³², not 2³².
#[test]
fn negative_int_cast_to_nat_truncates_signed() {
    use lean_obj::Value;
    let i = Int::from_parts(true, &[1u64 << 32]);
    let as_nat = Nat::from_obj(i.into_obj());
    assert_eq!(n::uint64_of_big_nat(&as_nat), 0xFFFF_FFFF_0000_0000);
    assert_eq!(n::uint32_of_big_nat(&as_nat), 0);
    assert_eq!(n::uint8_of_big_nat(&as_nat), 0);
    let j = Int::from_parts(true, &[(1u64 << 32) + 5]);
    let as_nat = Nat::from_obj(j.into_obj());
    assert_eq!(
        n::uint64_of_big_nat(&as_nat),
        ((1u64 << 32) + 5).wrapping_neg()
    );
    assert_eq!(n::uint8_of_big_nat(&as_nat), 5u8.wrapping_neg());
    // a positive big number is unchanged
    let k = Nat::from_limbs(&[7, 1]);
    assert_eq!(n::uint64_of_big_nat(&k), 7);
}

/// spec 010 FR2 (Lean #16014): `Nat.pow`'s machine-word path gives the big-number path's result
/// on every boxed base and exponent around the 64- and 128-bit boundaries, boxed or not.
#[test]
fn small_pow_matches_big() {
    use slean_rt_core::nat::pow_mag;
    let bases: Vec<usize> = vec![
        0,
        1,
        2,
        3,
        7,
        10,
        255,
        256,
        1 << 31,
        (1 << 32) - 1,
        1 << 32,
        3_037_000_499,
        3_037_000_500,
        1 << 62,
        (1 << 63) - 1,
    ];
    for &a in &bases {
        for e in [
            0usize, 1, 2, 3, 4, 5, 31, 32, 33, 62, 63, 64, 65, 126, 127, 128, 129, 200,
        ] {
            let got = nat_big(&n::pow(&Nat::small(a), &Nat::small(e)));
            let mut want = if a == 0 {
                if e == 0 { vec![1] } else { vec![] }
            } else {
                pow_mag(&[a as u64], e)
            };
            while want.last() == Some(&0) {
                want.pop();
            }
            assert!(got.mag == want && !got.neg, "{a} ^ {e}");
        }
    }
}
