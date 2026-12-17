//! `Init.Data.UInt.Basic` (src/Init/Data/UInt/Basic.lean, Lean v4.36.0): powers of fixed-width
//! unsigned integers.
//!
//! Lean defines `UIntN.pow x n` by `n` wrapping multiplications (`x ^ (n + 1) = x ^ n * x`, not
//! overridden at runtime: lean4#7887). The port computes the same wrapped power by squaring over
//! the bits of `n`, in `O(log n)` multiplications.

use crate::arith::num::{bit_len, test_bit};
use lean_obj::Nat;

/// `x ^ n` wrapping at the width of `T`, by squaring.
pub(crate) fn wrapping_pow<T: Copy>(x: T, n: &Nat, one: T, mul: impl Fn(T, T) -> T) -> T {
    let mut r = one;
    let bits = bit_len(n);
    for i in (0..bits).rev() {
        r = mul(r, r);
        if test_bit(n, &crate::arith::num::nat(i)) {
            r = mul(r, x);
        }
    }
    r
}

/// `UInt8.pow x n`.
#[lean_obj::lean_export("UInt8.pow", boxed)]
pub fn u_int8_pow(x: u8, n: &Nat) -> u8 {
    wrapping_pow(x, n, 1, u8::wrapping_mul)
}

/// `UInt16.pow x n`.
#[lean_obj::lean_export("UInt16.pow", boxed)]
pub fn u_int16_pow(x: u16, n: &Nat) -> u16 {
    wrapping_pow(x, n, 1, u16::wrapping_mul)
}

/// `UInt32.pow x n`.
#[lean_obj::lean_export("UInt32.pow", boxed)]
pub fn u_int32_pow(x: u32, n: &Nat) -> u32 {
    wrapping_pow(x, n, 1, u32::wrapping_mul)
}

/// `UInt64.pow x n`.
#[lean_obj::lean_export("UInt64.pow", boxed)]
pub fn u_int64_pow(x: u64, n: &Nat) -> u64 {
    wrapping_pow(x, n, 1, u64::wrapping_mul)
}

/// `USize.pow x n`.
#[lean_obj::lean_export("USize.pow", boxed)]
pub fn u_size_pow(x: usize, n: &Nat) -> usize {
    wrapping_pow(x, n, 1, usize::wrapping_mul)
}

/// `a % n`, `UIntN.modn a n` (`⟨Fin.modn a.toFin n⟩`): `a` itself for `n = 0`, and for an `n`
/// past 64 bits, which exceeds `a`.
fn modn(a: u64, n: &Nat) -> u64 {
    match n.to_u64() {
        Some(m) if m != 0 => a % m,
        _ => a,
    }
}

/// `UInt8.modn a n`.
#[lean_obj::lean_export("UInt8.modn", boxed)]
pub fn u_int8_modn(a: u8, n: &Nat) -> u8 {
    modn(u64::from(a), n) as u8
}

/// `UInt16.modn a n`.
#[lean_obj::lean_export("UInt16.modn", boxed)]
pub fn u_int16_modn(a: u16, n: &Nat) -> u16 {
    modn(u64::from(a), n) as u16
}

/// `UInt32.modn a n`.
#[lean_obj::lean_export("UInt32.modn", boxed)]
pub fn u_int32_modn(a: u32, n: &Nat) -> u32 {
    modn(u64::from(a), n) as u32
}

/// `UInt64.modn a n`.
#[lean_obj::lean_export("UInt64.modn", boxed)]
pub fn u_int64_modn(a: u64, n: &Nat) -> u64 {
    modn(a, n)
}

/// `USize.modn a n`.
#[lean_obj::lean_export("USize.modn", boxed)]
pub fn u_size_modn(a: usize, n: &Nat) -> usize {
    modn(a as u64, n) as usize
}

/// `instMinUSize`'s function: `if x ≤ y then x else y`.
#[lean_obj::lean_export("instMinUSize._lam_0", boxed)]
pub fn inst_min_usize_lam(x: usize, y: usize) -> usize {
    if x <= y { x } else { y }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;

    /// spec 002 FR29: `UIntN.modn a n` is `a % n`, `a` for `n = 0` and for an `n` past 64 bits;
    /// `USize.pow` wraps like repeated multiplication.
    #[test]
    fn remainders_by_a_natural_number_and_word_powers() {
        assert_eq!(u_int8_modn(200, &nat(7)), 4);
        assert_eq!(u_int8_modn(200, &nat(0)), 200);
        assert_eq!(u_int16_modn(65_535, &nat(1000)), 535);
        assert_eq!(u_int32_modn(7, &nat(1).shiftl(&nat(70))), 7);
        assert_eq!(u_int64_modn(u64::MAX, &nat(u64::MAX)), 0);
        assert_eq!(u_size_modn(10, &nat(3)), 1);
        assert_eq!(u_size_pow(3, &nat(5)), 243);
        assert_eq!(u_size_pow(2, &nat(64)), 0);
        assert_eq!(u_size_pow(usize::MAX, &nat(3)), usize::MAX);
        assert_eq!(u_size_pow(5, &nat(0)), 1);
    }

    /// spec 002 FR29: the fixed-width powers are Lean's repeated wrapping multiplications.
    #[test]
    fn fixed_width_powers_wrap_like_repeated_multiplication() {
        for x in [0u64, 1, 2, 3, 7, 255, 256, 65_535, 0xdead_beef, u64::MAX] {
            let mut r = 1u64;
            for n in 0u64..=70 {
                assert_eq!(u_int64_pow(x, &nat(n)), r, "{x} ^ {n}");
                assert_eq!(
                    u_int32_pow(x as u32, &nat(n)),
                    (x as u32).wrapping_pow(n as u32)
                );
                assert_eq!(
                    u_int16_pow(x as u16, &nat(n)),
                    (x as u16).wrapping_pow(n as u32)
                );
                assert_eq!(
                    u_int8_pow(x as u8, &nat(n)),
                    (x as u8).wrapping_pow(n as u32)
                );
                r = r.wrapping_mul(x);
            }
        }
        // A big exponent: 3 ^ (2 ^ 70) mod 2 ^ 8 by squaring: 3 has order 64 mod 256.
        assert_eq!(u_int8_pow(3, &nat(1).shiftl(&nat(70))), 1);
    }
}

// ---- `Max`/`Min` instance lambdas (Init/Data/UInt/Basic.lean): `max x y := if x ≤ y then y else
// x`, `min x y := if x ≤ y then x else y`; ported for a pure-Rust link (spec 002 FR28; frontend,
// at the coordinator's request). ----

/// `instMaxUInt8`'s `max` (`_lam_0`).
#[lean_obj::lean_export("instMaxUInt8._lam_0", boxed)]
pub fn inst_max_uint8_lam(x: u8, y: u8) -> u8 {
    x.max(y)
}

/// `instMinUInt8`'s `min` (`_lam_0`).
#[lean_obj::lean_export("instMinUInt8._lam_0", boxed)]
pub fn inst_min_uint8_lam(x: u8, y: u8) -> u8 {
    x.min(y)
}

/// `instMaxUInt16`'s `max` (`_lam_0`).
#[lean_obj::lean_export("instMaxUInt16._lam_0", boxed)]
pub fn inst_max_uint16_lam(x: u16, y: u16) -> u16 {
    x.max(y)
}

/// `instMinUInt16`'s `min` (`_lam_0`).
#[lean_obj::lean_export("instMinUInt16._lam_0", boxed)]
pub fn inst_min_uint16_lam(x: u16, y: u16) -> u16 {
    x.min(y)
}

/// `instMaxUInt64`'s `max` (`_lam_0`).
#[lean_obj::lean_export("instMaxUInt64._lam_0", boxed)]
pub fn inst_max_uint64_lam(x: u64, y: u64) -> u64 {
    x.max(y)
}

/// `instMinUInt64`'s `min` (`_lam_0`).
#[lean_obj::lean_export("instMinUInt64._lam_0", boxed)]
pub fn inst_min_uint64_lam(x: u64, y: u64) -> u64 {
    x.min(y)
}

/// `instMaxUSize`'s `max` (`_lam_0`).
#[lean_obj::lean_export("instMaxUSize._lam_0", boxed)]
pub fn inst_max_usize_lam(x: usize, y: usize) -> usize {
    x.max(y)
}
