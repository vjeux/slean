//! Helpers on lean-obj's numbers shared by the ports: small constants, powers of two, bit lengths
//! and the signs of integers, each the value Lean's definition computes.

use lean_obj::{Int, Nat};
use std::cmp::Ordering;

/// `n` as a Lean natural number.
pub(crate) fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}

/// `n` as a Lean integer.
pub(crate) fn int(n: i64) -> Int {
    Int::from_i64(n)
}

/// `2 ^ w`.
pub(crate) fn two_pow(w: &Nat) -> Nat {
    nat(1).shiftl(w)
}

/// Whether `x < 2 ^ w`, without building `2 ^ w`.
pub(crate) fn lt_two_pow(x: &Nat, w: &Nat) -> bool {
    match w.to_u64() {
        Some(w) => x.bits() <= w,
        // A width beyond u64 bits bounds every number this process can hold.
        None => true,
    }
}

/// `x % 2 ^ w` (`BitVec.ofNat w x`'s value): `x` itself when it is below `2 ^ w`, its low `w` bits
/// otherwise.
pub(crate) fn mod_two_pow(x: &Nat, w: &Nat) -> Nat {
    slean_rt::bits::of_nat(w, x).unwrap_or_else(|| {
        // (a power past all of the number's bits gives the same as the first one of these, and `2 ^ w` may have no room)
        let past = nat(x.bits() + 1);
        x.modulo(&two_pow((&past).min(w)))
    })
}

pub(crate) use slean_rt::nat::test_bit;

/// The sign of `i`.
pub(crate) fn sign(i: &Int) -> Ordering {
    i.cmp(&int(0))
}

/// Whether `i < 0`.
pub(crate) fn is_neg(i: &Int) -> bool {
    sign(i) == Ordering::Less
}

/// Whether `i = 0`.
pub(crate) fn is_zero(i: &Int) -> bool {
    sign(i) == Ordering::Equal
}

/// `(n : Int)`.
pub(crate) fn of_nat(n: &Nat) -> Int {
    Int::of_nat(n)
}

/// `Int.subNatNat m n`: `m - n` as an integer.
pub(crate) fn sub_nat_nat(m: &Nat, n: &Nat) -> Int {
    of_nat(m).sub(&of_nat(n))
}

/// `x ^ n` for an integer and a natural exponent (`Int.pow`): the magnitude's power, negative for
/// a negative base and an odd exponent.
pub(crate) fn int_pow(x: &Int, n: &Nat) -> Int {
    let mag = of_nat(&x.nat_abs().pow(n));
    if is_neg(x) && test_bit(n, &nat(0)) {
        mag.neg()
    } else {
        mag
    }
}
