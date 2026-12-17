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

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_instmaxuint16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxUInt16___lam__0___boxed" / 2;
        pap fn p_l_instmaxuint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxUInt64___lam__0___boxed" / 2;
        pap fn p_l_instmaxuint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxUInt8___lam__0___boxed" / 2;
        pap fn p_l_instmaxusize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxUSize___lam__0___boxed" / 2;
        pap fn p_l_instminuint16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinUInt16___lam__0___boxed" / 2;
        pap fn p_l_instminuint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinUInt64___lam__0___boxed" / 2;
        pap fn p_l_instminuint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinUInt8___lam__0___boxed" / 2;
        pap fn p_l_instminusize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinUSize___lam__0___boxed" / 2;
        pap fn p_l_uint16_add_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_add___boxed" / 2;
        pap fn p_l_uint16_complement_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_complement___boxed" / 1;
        pap fn p_l_uint16_div_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_div___boxed" / 2;
        pap fn p_l_uint16_land_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_land___boxed" / 2;
        pap fn p_l_uint16_lor_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_lor___boxed" / 2;
        pap fn p_l_uint16_mod_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_mod___boxed" / 2;
        pap fn p_l_uint16_modn_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_modn___boxed" / 2;
        pap fn p_l_uint16_mul_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_mul___boxed" / 2;
        pap fn p_l_uint16_neg_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_neg___boxed" / 1;
        pap fn p_l_uint16_pow_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_pow___boxed" / 2;
        pap fn p_l_uint16_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_shiftLeft___boxed" / 2;
        pap fn p_l_uint16_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_shiftRight___boxed" / 2;
        pap fn p_l_uint16_sub_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_sub___boxed" / 2;
        pap fn p_l_uint16_xor_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_xor___boxed" / 2;
        pap fn p_l_uint32_complement_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_complement___boxed" / 1;
        pap fn p_l_uint32_div_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_div___boxed" / 2;
        pap fn p_l_uint32_land_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_land___boxed" / 2;
        pap fn p_l_uint32_lor_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_lor___boxed" / 2;
        pap fn p_l_uint32_mod_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_mod___boxed" / 2;
        pap fn p_l_uint32_modn_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_modn___boxed" / 2;
        pap fn p_l_uint32_mul_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_mul___boxed" / 2;
        pap fn p_l_uint32_neg_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_neg___boxed" / 1;
        pap fn p_l_uint32_pow_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_pow___boxed" / 2;
        pap fn p_l_uint32_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_shiftLeft___boxed" / 2;
        pap fn p_l_uint32_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_shiftRight___boxed" / 2;
        pap fn p_l_uint32_xor_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_xor___boxed" / 2;
        pap fn p_l_uint64_add_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_add___boxed" / 2;
        pap fn p_l_uint64_complement_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_complement___boxed" / 1;
        pap fn p_l_uint64_div_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_div___boxed" / 2;
        pap fn p_l_uint64_land_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_land___boxed" / 2;
        pap fn p_l_uint64_lor_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_lor___boxed" / 2;
        pap fn p_l_uint64_mod_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_mod___boxed" / 2;
        pap fn p_l_uint64_modn_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_modn___boxed" / 2;
        pap fn p_l_uint64_mul_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_mul___boxed" / 2;
        pap fn p_l_uint64_neg_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_neg___boxed" / 1;
        pap fn p_l_uint64_pow_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_pow___boxed" / 2;
        pap fn p_l_uint64_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_shiftLeft___boxed" / 2;
        pap fn p_l_uint64_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_shiftRight___boxed" / 2;
        pap fn p_l_uint64_sub_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_sub___boxed" / 2;
        pap fn p_l_uint64_xor_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_xor___boxed" / 2;
        pap fn p_l_uint8_add_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_add___boxed" / 2;
        pap fn p_l_uint8_complement_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_complement___boxed" / 1;
        pap fn p_l_uint8_div_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_div___boxed" / 2;
        pap fn p_l_uint8_land_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_land___boxed" / 2;
        pap fn p_l_uint8_lor_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_lor___boxed" / 2;
        pap fn p_l_uint8_mod_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_mod___boxed" / 2;
        pap fn p_l_uint8_modn_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_modn___boxed" / 2;
        pap fn p_l_uint8_mul_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_mul___boxed" / 2;
        pap fn p_l_uint8_neg_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_neg___boxed" / 1;
        pap fn p_l_uint8_pow_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_pow___boxed" / 2;
        pap fn p_l_uint8_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_shiftLeft___boxed" / 2;
        pap fn p_l_uint8_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_shiftRight___boxed" / 2;
        pap fn p_l_uint8_sub_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_sub___boxed" / 2;
        pap fn p_l_uint8_xor_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_xor___boxed" / 2;
        pap fn p_l_usize_complement_boxed_0() -> lean_obj::closure::Closure = "l_USize_complement___boxed" / 1;
        pap fn p_l_usize_div_boxed_0() -> lean_obj::closure::Closure = "l_USize_div___boxed" / 2;
        pap fn p_l_usize_land_boxed_0() -> lean_obj::closure::Closure = "l_USize_land___boxed" / 2;
        pap fn p_l_usize_lor_boxed_0() -> lean_obj::closure::Closure = "l_USize_lor___boxed" / 2;
        pap fn p_l_usize_mod_boxed_0() -> lean_obj::closure::Closure = "l_USize_mod___boxed" / 2;
        pap fn p_l_usize_modn_boxed_0() -> lean_obj::closure::Closure = "l_USize_modn___boxed" / 2;
        pap fn p_l_usize_mul_boxed_0() -> lean_obj::closure::Closure = "l_USize_mul___boxed" / 2;
        pap fn p_l_usize_neg_boxed_0() -> lean_obj::closure::Closure = "l_USize_neg___boxed" / 1;
        pap fn p_l_usize_pow_boxed_0() -> lean_obj::closure::Closure = "l_USize_pow___boxed" / 2;
        pap fn p_l_usize_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_USize_shiftLeft___boxed" / 2;
        pap fn p_l_usize_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_USize_shiftRight___boxed" / 2;
        pap fn p_l_usize_xor_boxed_0() -> lean_obj::closure::Closure = "l_USize_xor___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instadduint16 "instAddUInt16" = { obj(p_l_uint16_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instadduint64 "instAddUInt64" = { obj(p_l_uint64_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instadduint8 "instAddUInt8" = { obj(p_l_uint8_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instandopuint16 "instAndOpUInt16" = { obj(p_l_uint16_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instandopuint32 "instAndOpUInt32" = { obj(p_l_uint32_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instandopuint64 "instAndOpUInt64" = { obj(p_l_uint64_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instandopuint8 "instAndOpUInt8" = { obj(p_l_uint8_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpUSize", module = "Init.Data.UInt.Basic")] pub c_l_instandopusize "instAndOpUSize" = { obj(p_l_usize_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instcomplementuint16 "instComplementUInt16" = { obj(p_l_uint16_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instcomplementuint32 "instComplementUInt32" = { obj(p_l_uint32_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instcomplementuint64 "instComplementUInt64" = { obj(p_l_uint64_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instcomplementuint8 "instComplementUInt8" = { obj(p_l_uint8_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementUSize", module = "Init.Data.UInt.Basic")] pub c_l_instcomplementusize "instComplementUSize" = { obj(p_l_usize_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instdivuint16 "instDivUInt16" = { obj(p_l_uint16_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instdivuint32 "instDivUInt32" = { obj(p_l_uint32_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instdivuint64 "instDivUInt64" = { obj(p_l_uint64_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instdivuint8 "instDivUInt8" = { obj(p_l_uint8_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivUSize", module = "Init.Data.UInt.Basic")] pub c_l_instdivusize "instDivUSize" = { obj(p_l_usize_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHModUInt16Nat", module = "Init.Data.UInt.Basic")] pub c_l_insthmoduint16nat "instHModUInt16Nat" = { obj(p_l_uint16_modn_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHModUInt32Nat", module = "Init.Data.UInt.Basic")] pub c_l_insthmoduint32nat "instHModUInt32Nat" = { obj(p_l_uint32_modn_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHModUInt64Nat", module = "Init.Data.UInt.Basic")] pub c_l_insthmoduint64nat "instHModUInt64Nat" = { obj(p_l_uint64_modn_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHModUInt8Nat", module = "Init.Data.UInt.Basic")] pub c_l_insthmoduint8nat "instHModUInt8Nat" = { obj(p_l_uint8_modn_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHModUSizeNat", module = "Init.Data.UInt.Basic")] pub c_l_insthmodusizenat "instHModUSizeNat" = { obj(p_l_usize_modn_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instleuint16 "instLEUInt16" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instleuint64 "instLEUInt64" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instltuint16 "instLTUInt16" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instltuint64 "instLTUInt64" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instmaxuint16 "instMaxUInt16" = { obj(p_l_instmaxuint16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instmaxuint64 "instMaxUInt64" = { obj(p_l_instmaxuint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instmaxuint8 "instMaxUInt8" = { obj(p_l_instmaxuint8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxUSize", module = "Init.Data.UInt.Basic")] pub c_l_instmaxusize "instMaxUSize" = { obj(p_l_instmaxusize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instminuint16 "instMinUInt16" = { obj(p_l_instminuint16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instminuint64 "instMinUInt64" = { obj(p_l_instminuint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instminuint8 "instMinUInt8" = { obj(p_l_instminuint8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinUSize", module = "Init.Data.UInt.Basic")] pub c_l_instminusize "instMinUSize" = { obj(p_l_instminusize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instmoduint16 "instModUInt16" = { obj(p_l_uint16_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instmoduint32 "instModUInt32" = { obj(p_l_uint32_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instmoduint64 "instModUInt64" = { obj(p_l_uint64_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instmoduint8 "instModUInt8" = { obj(p_l_uint8_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModUSize", module = "Init.Data.UInt.Basic")] pub c_l_instmodusize "instModUSize" = { obj(p_l_usize_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instmuluint16 "instMulUInt16" = { obj(p_l_uint16_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instmuluint32 "instMulUInt32" = { obj(p_l_uint32_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instmuluint64 "instMulUInt64" = { obj(p_l_uint64_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instmuluint8 "instMulUInt8" = { obj(p_l_uint8_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulUSize", module = "Init.Data.UInt.Basic")] pub c_l_instmulusize "instMulUSize" = { obj(p_l_usize_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNegUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instneguint16 "instNegUInt16" = { obj(p_l_uint16_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNegUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instneguint32 "instNegUInt32" = { obj(p_l_uint32_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNegUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instneguint64 "instNegUInt64" = { obj(p_l_uint64_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNegUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instneguint8 "instNegUInt8" = { obj(p_l_uint8_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNegUSize", module = "Init.Data.UInt.Basic")] pub c_l_instnegusize "instNegUSize" = { obj(p_l_usize_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instoropuint16 "instOrOpUInt16" = { obj(p_l_uint16_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instoropuint32 "instOrOpUInt32" = { obj(p_l_uint32_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instoropuint64 "instOrOpUInt64" = { obj(p_l_uint64_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instoropuint8 "instOrOpUInt8" = { obj(p_l_uint8_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpUSize", module = "Init.Data.UInt.Basic")] pub c_l_instoropusize "instOrOpUSize" = { obj(p_l_usize_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowUInt16Nat", module = "Init.Data.UInt.Basic")] pub c_l_instpowuint16nat "instPowUInt16Nat" = { obj(p_l_uint16_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowUInt32Nat", module = "Init.Data.UInt.Basic")] pub c_l_instpowuint32nat "instPowUInt32Nat" = { obj(p_l_uint32_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowUInt64Nat", module = "Init.Data.UInt.Basic")] pub c_l_instpowuint64nat "instPowUInt64Nat" = { obj(p_l_uint64_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowUInt8Nat", module = "Init.Data.UInt.Basic")] pub c_l_instpowuint8nat "instPowUInt8Nat" = { obj(p_l_uint8_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowUSizeNat", module = "Init.Data.UInt.Basic")] pub c_l_instpowusizenat "instPowUSizeNat" = { obj(p_l_usize_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instshiftleftuint16 "instShiftLeftUInt16" = { obj(p_l_uint16_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instshiftleftuint32 "instShiftLeftUInt32" = { obj(p_l_uint32_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instshiftleftuint64 "instShiftLeftUInt64" = { obj(p_l_uint64_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instshiftleftuint8 "instShiftLeftUInt8" = { obj(p_l_uint8_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftUSize", module = "Init.Data.UInt.Basic")] pub c_l_instshiftleftusize "instShiftLeftUSize" = { obj(p_l_usize_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instshiftrightuint16 "instShiftRightUInt16" = { obj(p_l_uint16_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instshiftrightuint32 "instShiftRightUInt32" = { obj(p_l_uint32_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instshiftrightuint64 "instShiftRightUInt64" = { obj(p_l_uint64_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instshiftrightuint8 "instShiftRightUInt8" = { obj(p_l_uint8_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightUSize", module = "Init.Data.UInt.Basic")] pub c_l_instshiftrightusize "instShiftRightUSize" = { obj(p_l_usize_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instsubuint16 "instSubUInt16" = { obj(p_l_uint16_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instsubuint64 "instSubUInt64" = { obj(p_l_uint64_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instsubuint8 "instSubUInt8" = { obj(p_l_uint8_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpUInt16", module = "Init.Data.UInt.Basic")] pub c_l_instxoropuint16 "instXorOpUInt16" = { obj(p_l_uint16_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpUInt32", module = "Init.Data.UInt.Basic")] pub c_l_instxoropuint32 "instXorOpUInt32" = { obj(p_l_uint32_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpUInt64", module = "Init.Data.UInt.Basic")] pub c_l_instxoropuint64 "instXorOpUInt64" = { obj(p_l_uint64_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpUInt8", module = "Init.Data.UInt.Basic")] pub c_l_instxoropuint8 "instXorOpUInt8" = { obj(p_l_uint8_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpUSize", module = "Init.Data.UInt.Basic")] pub c_l_instxoropusize "instXorOpUSize" = { obj(p_l_usize_xor_boxed_0()) } }
}
