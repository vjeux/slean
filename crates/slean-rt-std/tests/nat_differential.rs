//! slean-rt-std's big `Nat` and `Int` functions against slean-rt-core's limb arithmetic (`Big`)
//! on 20,000 random pairs each: boxed, one-limb, few-limb and many-limb numbers.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::{Int, Nat};
use slean_rt::nat::Big;
use slean_rt_full as _;
use slean_rt_std::nat as n;
use std::cmp::Ordering as Ord;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
}

fn rng(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}

fn rand_big(s: &mut u64, neg_ok: bool) -> Big {
    let n = match rng(s) % 6 {
        0 => 0,
        1 | 2 => 1,
        3 => 2,
        4 => 1 + (rng(s) % 8) as usize,
        _ => 30 + (rng(s) % 50) as usize,
    };
    let mut mag: Vec<u64> = (0..n)
        .map(|_| match rng(s) % 4 {
            0 => 0,
            1 => u64::MAX,
            _ => rng(s),
        })
        .collect();
    if rng(s) % 3 == 0 && !mag.is_empty() {
        mag[0] %= 1000;
        mag.truncate(1);
    }
    while mag.last() == Some(&0) {
        mag.pop();
    }
    let neg = neg_ok && rng(s) % 2 == 0 && !mag.is_empty();
    Big { neg, mag }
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

fn int_big(a: &Int) -> Big {
    match a.parts() {
        Some((neg, mag)) => Big {
            neg,
            mag: mag.to_vec(),
        },
        None => Big::from_i64(a.to_i64().expect("boxed")),
    }
}

/// spec 010 FR2: Lean's Nat results.
#[test]
fn nat_ops_match_big() {
    let mut s = 0x1234_5678_9abc_def1u64;
    for _ in 0..20_000 {
        let (x, y) = (rand_big(&mut s, false), rand_big(&mut s, false));
        let (a, b) = (Nat::from_limbs(&x.mag), Nat::from_limbs(&y.mag));
        if a.limbs().is_none() && b.limbs().is_none() {
            continue;
        }
        let what = || format!("{} {}", x.to_decimal(), y.to_decimal());
        assert!(nat_big(&n::big_add(&a, &b)) == x.add(&y), "add {}", what());
        assert!(nat_big(&n::big_mul(&a, &b)) == x.mul(&y), "mul {}", what());
        let d = if x.cmp(&y) == Ord::Less {
            Big::from_u64(0)
        } else {
            x.sub(&y)
        };
        assert!(nat_big(&n::big_sub(&a, &b)) == d, "sub {}", what());
        if !y.is_zero() {
            let (q, r) = x.tdiv_qr(&y);
            assert!(nat_big(&n::big_div(&a, &b)) == q, "div {}", what());
            assert!(nat_big(&n::big_mod(&a, &b)) == r, "mod {}", what());
        }
        assert_eq!(n::big_lt(&a, &b), x.cmp(&y) == Ord::Less, "lt {}", what());
        assert_eq!(
            n::big_le(&a, &b),
            x.cmp(&y) != Ord::Greater,
            "le {}",
            what()
        );
        assert_eq!(n::big_eq(&a, &b), x == y, "eq {}", what());
        if a.limbs().is_some() {
            let one = Big::from_u64(1);
            assert!(nat_big(&n::big_succ(&a)) == x.add(&one), "succ {}", what());
            assert_eq!(n::uint64_of_big_nat(&a), x.mod64(), "uint64_of {}", what());
        }
    }
}

/// spec 010 FR2: Lean's Int results.
#[test]
fn int_ops_match_big() {
    let mut s = 0x0fed_cba9_8765_4321u64;
    for _ in 0..20_000 {
        let (x, y) = (rand_big(&mut s, true), rand_big(&mut s, true));
        let (a, b) = (
            Int::from_parts(x.neg, &x.mag),
            Int::from_parts(y.neg, &y.mag),
        );
        if a.parts().is_none() && b.parts().is_none() {
            continue;
        }
        let what = || format!("{} {}", x.to_decimal(), y.to_decimal());
        assert!(
            int_big(&n::int_big_add(&a, &b)) == x.add(&y),
            "add {}",
            what()
        );
        assert!(
            int_big(&n::int_big_sub(&a, &b)) == x.sub(&y),
            "sub {}",
            what()
        );
        assert!(
            int_big(&n::int_big_mul(&a, &b)) == x.mul(&y),
            "mul {}",
            what()
        );
        assert_eq!(
            n::int_big_lt(&a, &b),
            x.cmp(&y) == Ord::Less,
            "lt {}",
            what()
        );
        assert_eq!(
            n::int_big_le(&a, &b),
            x.cmp(&y) != Ord::Greater,
            "le {}",
            what()
        );
        assert_eq!(n::int_big_eq(&a, &b), x == y, "eq {}", what());
        if a.parts().is_some() {
            assert!(int_big(&n::int_big_neg(&a)) == x.neg(), "neg {}", what());
            assert_eq!(
                n::int64_of_big_int(&a),
                x.mod64() as i64,
                "int64_of {}",
                what()
            );
        }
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
    use slean_rt::nat::pow_mag;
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
