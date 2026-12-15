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
pub fn u_int8_pow(x: u8, n: &Nat) -> u8 {
    wrapping_pow(x, n, 1, u8::wrapping_mul)
}

/// `UInt16.pow x n`.
pub fn u_int16_pow(x: u16, n: &Nat) -> u16 {
    wrapping_pow(x, n, 1, u16::wrapping_mul)
}

/// `UInt32.pow x n`.
pub fn u_int32_pow(x: u32, n: &Nat) -> u32 {
    wrapping_pow(x, n, 1, u32::wrapping_mul)
}

/// `UInt64.pow x n`.
pub fn u_int64_pow(x: u64, n: &Nat) -> u64 {
    wrapping_pow(x, n, 1, u64::wrapping_mul)
}

/// `instMinUSize`'s function: `if x ≤ y then x else y`.
pub fn inst_min_usize_lam(x: usize, y: usize) -> usize {
    if x <= y { x } else { y }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;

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
