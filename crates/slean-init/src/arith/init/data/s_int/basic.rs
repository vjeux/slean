//! `Init.Data.SInt.Basic` (src/Init/Data/SInt/Basic.lean, Lean v4.36.0): powers of fixed-width
//! signed integers, on their two's complement bits (as Lean's ABI passes them).
//!
//! `IntN.pow x n` is `n` wrapping multiplications, like `UIntN.pow` (lean4#7887); on the bits
//! that is the unsigned wrapped power, computed by squaring.

use crate::arith::init::data::u_int::basic::wrapping_pow;
use lean_obj::{Nat, Value};

/// `Int8.pow x n`.
#[lean_obj::lean_export("Int8.pow", boxed)]
pub fn int8_pow(x: u8, n: &Nat) -> u8 {
    wrapping_pow(x, n, 1, u8::wrapping_mul)
}

/// `Int16.pow x n`.
#[lean_obj::lean_export("Int16.pow", boxed)]
pub fn int16_pow(x: u16, n: &Nat) -> u16 {
    wrapping_pow(x, n, 1, u16::wrapping_mul)
}

/// `Int32.pow x n`.
#[lean_obj::lean_export("Int32.pow", boxed)]
pub fn int32_pow(x: u32, n: &Nat) -> u32 {
    wrapping_pow(x, n, 1, u32::wrapping_mul)
}

/// `Int64.pow x n`.
#[lean_obj::lean_export("Int64.pow", boxed)]
pub fn int64_pow(x: u64, n: &Nat) -> u64 {
    wrapping_pow(x, n, 1, u64::wrapping_mul)
}

/// `ISize.pow x n`.
#[lean_obj::lean_export("ISize.pow", boxed)]
pub fn i_size_pow(x: usize, n: &Nat) -> usize {
    wrapping_pow(x, n, 1, usize::wrapping_mul)
}

/// `instToStringInt8`'s function: `toString i.toInt`, the decimal of the signed byte.
#[lean_obj::lean_export("instToStringInt8._lam_0", boxed)]
pub fn inst_to_string_int8_lam(i: u8) -> lean_obj::Obj {
    lean_obj::LString::new(&(i as i8).to_string()).into_obj()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;

    /// spec 002 FR29: the signed powers wrap like signed machine multiplication.
    #[test]
    fn signed_powers_wrap_like_machine_multiplication() {
        for x in [-128i64, -7, -2, -1, 0, 1, 3, 127, i64::MIN, i64::MAX] {
            for n in 0u32..=70 {
                let nn = nat(u64::from(n));
                assert_eq!(int64_pow(x as u64, &nn) as i64, x.wrapping_pow(n));
                assert_eq!(int32_pow(x as u32, &nn) as i32, (x as i32).wrapping_pow(n));
                assert_eq!(int16_pow(x as u16, &nn) as i16, (x as i16).wrapping_pow(n));
                assert_eq!(int8_pow(x as u8, &nn) as i8, (x as i8).wrapping_pow(n));
            }
        }
    }
}

// ---- Instance lambdas (Init/Data/SInt/Basic.lean): `toString i := toString i.toInt`, `reprPrec
// i prec := reprPrec i.toInt prec`, `hash i := i.toUInt64`; ported for a pure-Rust link (spec
// 002 FR28; frontend, at the coordinator's request). ----

/// `toString` of a signed integer's value.
fn signed_to_string(v: i64) -> lean_obj::Obj {
    lean_obj::LString::new(&v.to_string()).into_obj()
}

/// `reprPrec` of a signed integer's value.
fn signed_repr(v: i64, prec: &lean_obj::Obj) -> lean_obj::Obj {
    crate::arith::init::data::int::repr::int_repr_prec(
        &lean_obj::Int::from_i64(v),
        Nat::cast_ref(prec),
    )
}

/// `instHashableInt64`'s `hash` (`_lam_0`): its bits (`Int64.toUInt64`).
#[lean_obj::lean_export("instHashableInt64._lam_0", boxed)]
pub fn inst_hashable_int64_lam(i: u64) -> u64 {
    i
}

/// `instToStringInt16`'s `toString` (`_lam_0`).
#[lean_obj::lean_export("instToStringInt16._lam_0", boxed)]
pub fn inst_to_string_int16_lam(i: u16) -> lean_obj::Obj {
    signed_to_string(i as i16 as i64)
}

/// `instToStringInt32`'s `toString` (`_lam_0`).
#[lean_obj::lean_export("instToStringInt32._lam_0", boxed)]
pub fn inst_to_string_int32_lam(i: u32) -> lean_obj::Obj {
    signed_to_string(i as i32 as i64)
}

/// `instToStringInt64`'s `toString` (`_lam_0`).
#[lean_obj::lean_export("instToStringInt64._lam_0", boxed)]
pub fn inst_to_string_int64_lam(i: u64) -> lean_obj::Obj {
    signed_to_string(i as i64)
}

/// `instToStringISize`'s `toString` (`_lam_0`).
#[lean_obj::lean_export("instToStringISize._lam_0", boxed)]
pub fn inst_to_string_isize_lam(i: usize) -> lean_obj::Obj {
    signed_to_string(i as isize as i64)
}

/// `instReprInt8`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprInt8._lam_0", boxed)]
pub fn inst_repr_int8_lam(i: u8, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as i8 as i64, prec)
}

/// `instReprInt16`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprInt16._lam_0", boxed)]
pub fn inst_repr_int16_lam(i: u16, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as i16 as i64, prec)
}

/// `instReprInt32`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprInt32._lam_0", boxed)]
pub fn inst_repr_int32_lam(i: u32, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as i32 as i64, prec)
}

/// `instReprInt64`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprInt64._lam_0", boxed)]
pub fn inst_repr_int64_lam(i: u64, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as i64, prec)
}

/// `instReprISize`'s `reprPrec` (`_lam_0`).
#[lean_obj::lean_export("instReprISize._lam_0", boxed)]
pub fn inst_repr_isize_lam(i: usize, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as isize as i64, prec)
}

/// The `Max` and `Min` instances of the signed integer types (Init/Data/SInt/Basic.lean:
/// `instance : Max Int8 := maxOfLe`, `minOfLe`), their `_lam_0`s: `max x y := ite (x ≤ y) y x`
/// and `min x y := ite (x ≤ y) x y` (Init/Prelude.lean), `≤` comparing as signed numbers
/// (`BitVec.sle`) over the unsigned bits the values are stored as.
macro_rules! signed_max_min {
    ($($(#[$max_lean:meta])* $max:ident, $(#[$min_lean:meta])* $min:ident: $u:ty => $i:ty;)*) => {$(
        #[doc = concat!("`maxOfLe`'s `max` at `", stringify!($i), "`'s signed type.")]
        $(#[$max_lean])* pub fn $max(x: $u, y: $u) -> $u {
            if (x as $i) <= (y as $i) { y } else { x }
        }
        #[doc = concat!("`minOfLe`'s `min` at `", stringify!($i), "`'s signed type.")]
        $(#[$min_lean])* pub fn $min(x: $u, y: $u) -> $u {
            if (x as $i) <= (y as $i) { x } else { y }
        }
    )*};
}

signed_max_min! {
    #[lean_obj::lean_export("instMaxInt8._lam_0", boxed)] inst_max_int8_lam_0, #[lean_obj::lean_export("instMinInt8._lam_0", boxed)] inst_min_int8_lam_0: u8 => i8;
    #[lean_obj::lean_export("instMaxInt16._lam_0", boxed)] inst_max_int16_lam_0, #[lean_obj::lean_export("instMinInt16._lam_0", boxed)] inst_min_int16_lam_0: u16 => i16;
    #[lean_obj::lean_export("instMaxInt32._lam_0", boxed)] inst_max_int32_lam_0, #[lean_obj::lean_export("instMinInt32._lam_0", boxed)] inst_min_int32_lam_0: u32 => i32;
    #[lean_obj::lean_export("instMaxInt64._lam_0", boxed)] inst_max_int64_lam_0, #[lean_obj::lean_export("instMinInt64._lam_0", boxed)] inst_min_int64_lam_0: u64 => i64;
    #[lean_obj::lean_export("instMaxISize._lam_0", boxed)] inst_max_isize_lam_0, #[lean_obj::lean_export("instMinISize._lam_0", boxed)] inst_min_isize_lam_0: usize => isize;
}

/// The signed types' `Ord` (Init/Data/Ord/SInt.lean: `compare x y := compareOfLessAndEq x y`,
/// `_lam_0`, an `Ordering`: `lt` 0, `eq` 1, `gt` 2) and `DecidableEq` (Init/Data/SInt/Basic.lean:
/// `instance : DecidableEq Int8 := Int8.decEq`, equal bits) instances, over the unsigned bits the
/// values are stored as, compared as signed numbers.
macro_rules! signed_ord_dec_eq {
    ($($(#[$ord_lean:meta])* $ord:ident, $(#[$deq_lean:meta])* $deq:ident: $u:ty => $i:ty;)*) => {$(
        #[doc = concat!("`compareOfLessAndEq x y` at `", stringify!($i), "`'s signed type.")]
        $(#[$ord_lean])* pub fn $ord(x: $u, y: $u) -> u8 {
            match (x as $i).cmp(&(y as $i)) {
                std::cmp::Ordering::Less => 0,
                std::cmp::Ordering::Equal => 1,
                std::cmp::Ordering::Greater => 2,
            }
        }
        #[doc = concat!("`decEq x y` at `", stringify!($i), "`'s signed type.")]
        $(#[$deq_lean])* pub fn $deq(x: $u, y: $u) -> bool {
            x == y
        }
    )*};
}

signed_ord_dec_eq! {
    #[lean_obj::lean_export("Int8.instOrd._lam_0", boxed)] int8_inst_ord_lam_0, #[lean_obj::lean_export("instDecidableEqInt8", boxed)] inst_decidable_eq_int8: u8 => i8;
    #[lean_obj::lean_export("Int16.instOrd._lam_0", boxed)] int16_inst_ord_lam_0, #[lean_obj::lean_export("instDecidableEqInt16", boxed)] inst_decidable_eq_int16: u16 => i16;
    #[lean_obj::lean_export("Int32.instOrd._lam_0", boxed)] int32_inst_ord_lam_0, #[lean_obj::lean_export("instDecidableEqInt32", boxed)] inst_decidable_eq_int32: u32 => i32;
    #[lean_obj::lean_export("Int64.instOrd._lam_0", boxed)] int64_inst_ord_lam_0, #[lean_obj::lean_export("instDecidableEqInt64", boxed)] inst_decidable_eq_int64: u64 => i64;
    #[lean_obj::lean_export("ISize.instOrd._lam_0", boxed)] isize_inst_ord_lam_0, #[lean_obj::lean_export("instDecidableEqISize", boxed)] inst_decidable_eq_isize: usize => isize;
}

/// `instance : DecidableEq Int := Int.decEq` (Init/Data/Int/Basic.lean): equal integers.
#[lean_obj::lean_export("Int.instDecidableEq", boxed)]
pub fn int_inst_decidable_eq(a: &lean_obj::Int, b: &lean_obj::Int) -> bool {
    a.cmp(b) == std::cmp::Ordering::Equal
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, nat, obj};
    lean_obj::import! {
        fn f_l_int_pow(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Int_pow";
        fn f_lean_int16_neg(a0: u16) -> u16 = "lean_int16_neg";
        fn f_lean_int32_neg(a0: u32) -> u32 = "lean_int32_neg";
        fn f_lean_int64_neg(a0: u64) -> u64 = "lean_int64_neg";
        fn f_lean_int8_neg(a0: u8) -> u8 = "lean_int8_neg";
        fn f_lean_int_neg(a0: &lean_obj::Obj) -> lean_obj::Obj = "lean_int_neg";
        fn f_lean_int_sub(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_int_sub";
        fn f_lean_isize_of_int(a0: &lean_obj::Obj) -> usize = "lean_isize_of_int";
        fn f_lean_nat_pow(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_nat_pow";
        fn f_lean_nat_sub(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "lean_nat_sub";
        fn f_lean_nat_to_int(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_nat_to_int";
        pap fn p_l_insthashableint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instHashableInt64___lam__0___boxed" / 1;
        pap fn p_l_instmaxint16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxInt16___lam__0___boxed" / 2;
        pap fn p_l_instmaxint32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxInt32___lam__0___boxed" / 2;
        pap fn p_l_instmaxint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxInt64___lam__0___boxed" / 2;
        pap fn p_l_instmaxint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxInt8___lam__0___boxed" / 2;
        pap fn p_l_instmaxisize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxISize___lam__0___boxed" / 2;
        pap fn p_l_instminint16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinInt16___lam__0___boxed" / 2;
        pap fn p_l_instminint32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinInt32___lam__0___boxed" / 2;
        pap fn p_l_instminint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinInt64___lam__0___boxed" / 2;
        pap fn p_l_instminint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinInt8___lam__0___boxed" / 2;
        pap fn p_l_instminisize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinISize___lam__0___boxed" / 2;
        pap fn p_l_instreprint16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprInt16___lam__0___boxed" / 2;
        pap fn p_l_instreprint32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprInt32___lam__0___boxed" / 2;
        pap fn p_l_instreprint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprInt64___lam__0___boxed" / 2;
        pap fn p_l_instreprint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprInt8___lam__0___boxed" / 2;
        pap fn p_l_instreprisize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprISize___lam__0___boxed" / 2;
        pap fn p_l_insttostringint16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringInt16___lam__0___boxed" / 1;
        pap fn p_l_insttostringint32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringInt32___lam__0___boxed" / 1;
        pap fn p_l_insttostringint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringInt64___lam__0___boxed" / 1;
        pap fn p_l_insttostringint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringInt8___lam__0___boxed" / 1;
        pap fn p_l_insttostringisize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringISize___lam__0___boxed" / 1;
        pap fn p_l_int16_add_boxed_0() -> lean_obj::closure::Closure = "l_Int16_add___boxed" / 2;
        pap fn p_l_int16_complement_boxed_0() -> lean_obj::closure::Closure = "l_Int16_complement___boxed" / 1;
        pap fn p_l_int16_div_boxed_0() -> lean_obj::closure::Closure = "l_Int16_div___boxed" / 2;
        pap fn p_l_int16_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Int16_instOrd___lam__0___boxed" / 2;
        pap fn p_l_int16_land_boxed_0() -> lean_obj::closure::Closure = "l_Int16_land___boxed" / 2;
        pap fn p_l_int16_lor_boxed_0() -> lean_obj::closure::Closure = "l_Int16_lor___boxed" / 2;
        pap fn p_l_int16_mod_boxed_0() -> lean_obj::closure::Closure = "l_Int16_mod___boxed" / 2;
        pap fn p_l_int16_mul_boxed_0() -> lean_obj::closure::Closure = "l_Int16_mul___boxed" / 2;
        pap fn p_l_int16_neg_boxed_0() -> lean_obj::closure::Closure = "l_Int16_neg___boxed" / 1;
        pap fn p_l_int16_pow_boxed_0() -> lean_obj::closure::Closure = "l_Int16_pow___boxed" / 2;
        pap fn p_l_int16_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_Int16_shiftLeft___boxed" / 2;
        pap fn p_l_int16_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_Int16_shiftRight___boxed" / 2;
        pap fn p_l_int16_sub_boxed_0() -> lean_obj::closure::Closure = "l_Int16_sub___boxed" / 2;
        pap fn p_l_int16_xor_boxed_0() -> lean_obj::closure::Closure = "l_Int16_xor___boxed" / 2;
        pap fn p_l_int32_add_boxed_0() -> lean_obj::closure::Closure = "l_Int32_add___boxed" / 2;
        pap fn p_l_int32_complement_boxed_0() -> lean_obj::closure::Closure = "l_Int32_complement___boxed" / 1;
        pap fn p_l_int32_div_boxed_0() -> lean_obj::closure::Closure = "l_Int32_div___boxed" / 2;
        pap fn p_l_int32_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Int32_instOrd___lam__0___boxed" / 2;
        pap fn p_l_int32_land_boxed_0() -> lean_obj::closure::Closure = "l_Int32_land___boxed" / 2;
        pap fn p_l_int32_lor_boxed_0() -> lean_obj::closure::Closure = "l_Int32_lor___boxed" / 2;
        pap fn p_l_int32_mod_boxed_0() -> lean_obj::closure::Closure = "l_Int32_mod___boxed" / 2;
        pap fn p_l_int32_mul_boxed_0() -> lean_obj::closure::Closure = "l_Int32_mul___boxed" / 2;
        pap fn p_l_int32_neg_boxed_0() -> lean_obj::closure::Closure = "l_Int32_neg___boxed" / 1;
        pap fn p_l_int32_pow_boxed_0() -> lean_obj::closure::Closure = "l_Int32_pow___boxed" / 2;
        pap fn p_l_int32_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_Int32_shiftLeft___boxed" / 2;
        pap fn p_l_int32_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_Int32_shiftRight___boxed" / 2;
        pap fn p_l_int32_sub_boxed_0() -> lean_obj::closure::Closure = "l_Int32_sub___boxed" / 2;
        pap fn p_l_int32_xor_boxed_0() -> lean_obj::closure::Closure = "l_Int32_xor___boxed" / 2;
        pap fn p_l_int64_add_boxed_0() -> lean_obj::closure::Closure = "l_Int64_add___boxed" / 2;
        pap fn p_l_int64_complement_boxed_0() -> lean_obj::closure::Closure = "l_Int64_complement___boxed" / 1;
        pap fn p_l_int64_div_boxed_0() -> lean_obj::closure::Closure = "l_Int64_div___boxed" / 2;
        pap fn p_l_int64_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Int64_instOrd___lam__0___boxed" / 2;
        pap fn p_l_int64_land_boxed_0() -> lean_obj::closure::Closure = "l_Int64_land___boxed" / 2;
        pap fn p_l_int64_lor_boxed_0() -> lean_obj::closure::Closure = "l_Int64_lor___boxed" / 2;
        pap fn p_l_int64_mod_boxed_0() -> lean_obj::closure::Closure = "l_Int64_mod___boxed" / 2;
        pap fn p_l_int64_mul_boxed_0() -> lean_obj::closure::Closure = "l_Int64_mul___boxed" / 2;
        pap fn p_l_int64_neg_boxed_0() -> lean_obj::closure::Closure = "l_Int64_neg___boxed" / 1;
        pap fn p_l_int64_pow_boxed_0() -> lean_obj::closure::Closure = "l_Int64_pow___boxed" / 2;
        pap fn p_l_int64_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_Int64_shiftLeft___boxed" / 2;
        pap fn p_l_int64_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_Int64_shiftRight___boxed" / 2;
        pap fn p_l_int64_sub_boxed_0() -> lean_obj::closure::Closure = "l_Int64_sub___boxed" / 2;
        pap fn p_l_int64_xor_boxed_0() -> lean_obj::closure::Closure = "l_Int64_xor___boxed" / 2;
        pap fn p_l_int8_add_boxed_0() -> lean_obj::closure::Closure = "l_Int8_add___boxed" / 2;
        pap fn p_l_int8_complement_boxed_0() -> lean_obj::closure::Closure = "l_Int8_complement___boxed" / 1;
        pap fn p_l_int8_div_boxed_0() -> lean_obj::closure::Closure = "l_Int8_div___boxed" / 2;
        pap fn p_l_int8_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Int8_instOrd___lam__0___boxed" / 2;
        pap fn p_l_int8_land_boxed_0() -> lean_obj::closure::Closure = "l_Int8_land___boxed" / 2;
        pap fn p_l_int8_lor_boxed_0() -> lean_obj::closure::Closure = "l_Int8_lor___boxed" / 2;
        pap fn p_l_int8_mod_boxed_0() -> lean_obj::closure::Closure = "l_Int8_mod___boxed" / 2;
        pap fn p_l_int8_mul_boxed_0() -> lean_obj::closure::Closure = "l_Int8_mul___boxed" / 2;
        pap fn p_l_int8_neg_boxed_0() -> lean_obj::closure::Closure = "l_Int8_neg___boxed" / 1;
        pap fn p_l_int8_pow_boxed_0() -> lean_obj::closure::Closure = "l_Int8_pow___boxed" / 2;
        pap fn p_l_int8_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_Int8_shiftLeft___boxed" / 2;
        pap fn p_l_int8_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_Int8_shiftRight___boxed" / 2;
        pap fn p_l_int8_sub_boxed_0() -> lean_obj::closure::Closure = "l_Int8_sub___boxed" / 2;
        pap fn p_l_int8_xor_boxed_0() -> lean_obj::closure::Closure = "l_Int8_xor___boxed" / 2;
        pap fn p_l_isize_add_boxed_0() -> lean_obj::closure::Closure = "l_ISize_add___boxed" / 2;
        pap fn p_l_isize_complement_boxed_0() -> lean_obj::closure::Closure = "l_ISize_complement___boxed" / 1;
        pap fn p_l_isize_div_boxed_0() -> lean_obj::closure::Closure = "l_ISize_div___boxed" / 2;
        pap fn p_l_isize_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ISize_instOrd___lam__0___boxed" / 2;
        pap fn p_l_isize_land_boxed_0() -> lean_obj::closure::Closure = "l_ISize_land___boxed" / 2;
        pap fn p_l_isize_lor_boxed_0() -> lean_obj::closure::Closure = "l_ISize_lor___boxed" / 2;
        pap fn p_l_isize_mod_boxed_0() -> lean_obj::closure::Closure = "l_ISize_mod___boxed" / 2;
        pap fn p_l_isize_mul_boxed_0() -> lean_obj::closure::Closure = "l_ISize_mul___boxed" / 2;
        pap fn p_l_isize_neg_boxed_0() -> lean_obj::closure::Closure = "l_ISize_neg___boxed" / 1;
        pap fn p_l_isize_pow_boxed_0() -> lean_obj::closure::Closure = "l_ISize_pow___boxed" / 2;
        pap fn p_l_isize_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_ISize_shiftLeft___boxed" / 2;
        pap fn p_l_isize_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_ISize_shiftRight___boxed" / 2;
        pap fn p_l_isize_sub_boxed_0() -> lean_obj::closure::Closure = "l_ISize_sub___boxed" / 2;
        pap fn p_l_isize_xor_boxed_0() -> lean_obj::closure::Closure = "l_ISize_xor___boxed" / 2;
        pap fn p_l_uint16_touint64_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_toUInt64___boxed" / 1;
        pap fn p_l_uint32_touint64_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_toUInt64___boxed" / 1;
        pap fn p_l_uint8_touint64_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_toUInt64___boxed" / 1;
        pap fn p_l_usize_touint64_boxed_0() -> lean_obj::closure::Closure = "l_USize_toUInt64___boxed" / 1;
    }
    lean_obj::global! {
        pub static G_L_SYSTEM_PLATFORM_NUMBITS: lean_obj::Obj = "l_System_Platform_numBits";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddInt16", module = "Init.Data.SInt.Basic")] pub c_l_instaddint16 "instAddInt16" = { obj(p_l_int16_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddInt32", module = "Init.Data.SInt.Basic")] pub c_l_instaddint32 "instAddInt32" = { obj(p_l_int32_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddInt64", module = "Init.Data.SInt.Basic")] pub c_l_instaddint64 "instAddInt64" = { obj(p_l_int64_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddInt8", module = "Init.Data.SInt.Basic")] pub c_l_instaddint8 "instAddInt8" = { obj(p_l_int8_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddISize", module = "Init.Data.SInt.Basic")] pub c_l_instaddisize "instAddISize" = { obj(p_l_isize_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpInt16", module = "Init.Data.SInt.Basic")] pub c_l_instandopint16 "instAndOpInt16" = { obj(p_l_int16_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpInt32", module = "Init.Data.SInt.Basic")] pub c_l_instandopint32 "instAndOpInt32" = { obj(p_l_int32_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpInt64", module = "Init.Data.SInt.Basic")] pub c_l_instandopint64 "instAndOpInt64" = { obj(p_l_int64_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpInt8", module = "Init.Data.SInt.Basic")] pub c_l_instandopint8 "instAndOpInt8" = { obj(p_l_int8_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAndOpISize", module = "Init.Data.SInt.Basic")] pub c_l_instandopisize "instAndOpISize" = { obj(p_l_isize_land_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementInt16", module = "Init.Data.SInt.Basic")] pub c_l_instcomplementint16 "instComplementInt16" = { obj(p_l_int16_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementInt32", module = "Init.Data.SInt.Basic")] pub c_l_instcomplementint32 "instComplementInt32" = { obj(p_l_int32_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementInt64", module = "Init.Data.SInt.Basic")] pub c_l_instcomplementint64 "instComplementInt64" = { obj(p_l_int64_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementInt8", module = "Init.Data.SInt.Basic")] pub c_l_instcomplementint8 "instComplementInt8" = { obj(p_l_int8_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instComplementISize", module = "Init.Data.SInt.Basic")] pub c_l_instcomplementisize "instComplementISize" = { obj(p_l_isize_complement_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivInt16", module = "Init.Data.SInt.Basic")] pub c_l_instdivint16 "instDivInt16" = { obj(p_l_int16_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivInt32", module = "Init.Data.SInt.Basic")] pub c_l_instdivint32 "instDivInt32" = { obj(p_l_int32_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivInt64", module = "Init.Data.SInt.Basic")] pub c_l_instdivint64 "instDivInt64" = { obj(p_l_int64_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivInt8", module = "Init.Data.SInt.Basic")] pub c_l_instdivint8 "instDivInt8" = { obj(p_l_int8_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivISize", module = "Init.Data.SInt.Basic")] pub c_l_instdivisize "instDivISize" = { obj(p_l_isize_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableInt16", module = "Init.Data.SInt.Basic")] pub c_l_insthashableint16 "instHashableInt16" = { obj(p_l_uint16_touint64_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableInt32", module = "Init.Data.SInt.Basic")] pub c_l_insthashableint32 "instHashableInt32" = { obj(p_l_uint32_touint64_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableInt64", module = "Init.Data.SInt.Basic")] pub c_l_insthashableint64 "instHashableInt64" = { obj(p_l_insthashableint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableInt8", module = "Init.Data.SInt.Basic")] pub c_l_insthashableint8 "instHashableInt8" = { obj(p_l_uint8_touint64_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableISize", module = "Init.Data.SInt.Basic")] pub c_l_insthashableisize "instHashableISize" = { obj(p_l_usize_touint64_boxed_0()) } }
    /// `instInhabitedInt16`
    #[lean_obj::lean_export("instInhabitedInt16", module = "Init.Data.SInt.Basic")]
    pub fn c_l_instinhabitedint16() -> u16 {
        let v392_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v392_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u16
    }
    /// `instInhabitedInt32`
    #[lean_obj::lean_export("instInhabitedInt32", module = "Init.Data.SInt.Basic")]
    pub fn c_l_instinhabitedint32() -> u32 {
        let v393_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v393_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u32
    }
    /// `instInhabitedInt64`
    #[lean_obj::lean_export("instInhabitedInt64", module = "Init.Data.SInt.Basic")]
    pub fn c_l_instinhabitedint64() -> u64 {
        let v394_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v394_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u64
    }
    /// `instInhabitedInt8`
    #[lean_obj::lean_export("instInhabitedInt8", module = "Init.Data.SInt.Basic")]
    pub fn c_l_instinhabitedint8() -> u8 {
        let v395_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v395_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u8
    }
    /// `instInhabitedISize`
    #[lean_obj::lean_export("instInhabitedISize", module = "Init.Data.SInt.Basic")]
    pub fn c_l_instinhabitedisize() -> usize {
        let v396_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v396_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as usize
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEInt16", module = "Init.Data.SInt.Basic")] pub c_l_instleint16 "instLEInt16" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEInt32", module = "Init.Data.SInt.Basic")] pub c_l_instleint32 "instLEInt32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEInt64", module = "Init.Data.SInt.Basic")] pub c_l_instleint64 "instLEInt64" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEInt8", module = "Init.Data.SInt.Basic")] pub c_l_instleint8 "instLEInt8" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEISize", module = "Init.Data.SInt.Basic")] pub c_l_instleisize "instLEISize" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTInt16", module = "Init.Data.SInt.Basic")] pub c_l_instltint16 "instLTInt16" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTInt32", module = "Init.Data.SInt.Basic")] pub c_l_instltint32 "instLTInt32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTInt64", module = "Init.Data.SInt.Basic")] pub c_l_instltint64 "instLTInt64" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTInt8", module = "Init.Data.SInt.Basic")] pub c_l_instltint8 "instLTInt8" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTISize", module = "Init.Data.SInt.Basic")] pub c_l_instltisize "instLTISize" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxInt16", module = "Init.Data.SInt.Basic")] pub c_l_instmaxint16 "instMaxInt16" = { obj(p_l_instmaxint16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxInt32", module = "Init.Data.SInt.Basic")] pub c_l_instmaxint32 "instMaxInt32" = { obj(p_l_instmaxint32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxInt64", module = "Init.Data.SInt.Basic")] pub c_l_instmaxint64 "instMaxInt64" = { obj(p_l_instmaxint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxInt8", module = "Init.Data.SInt.Basic")] pub c_l_instmaxint8 "instMaxInt8" = { obj(p_l_instmaxint8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxISize", module = "Init.Data.SInt.Basic")] pub c_l_instmaxisize "instMaxISize" = { obj(p_l_instmaxisize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinInt16", module = "Init.Data.SInt.Basic")] pub c_l_instminint16 "instMinInt16" = { obj(p_l_instminint16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinInt32", module = "Init.Data.SInt.Basic")] pub c_l_instminint32 "instMinInt32" = { obj(p_l_instminint32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinInt64", module = "Init.Data.SInt.Basic")] pub c_l_instminint64 "instMinInt64" = { obj(p_l_instminint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinInt8", module = "Init.Data.SInt.Basic")] pub c_l_instminint8 "instMinInt8" = { obj(p_l_instminint8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinISize", module = "Init.Data.SInt.Basic")] pub c_l_instminisize "instMinISize" = { obj(p_l_instminisize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModInt16", module = "Init.Data.SInt.Basic")] pub c_l_instmodint16 "instModInt16" = { obj(p_l_int16_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModInt32", module = "Init.Data.SInt.Basic")] pub c_l_instmodint32 "instModInt32" = { obj(p_l_int32_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModInt64", module = "Init.Data.SInt.Basic")] pub c_l_instmodint64 "instModInt64" = { obj(p_l_int64_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModInt8", module = "Init.Data.SInt.Basic")] pub c_l_instmodint8 "instModInt8" = { obj(p_l_int8_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instModISize", module = "Init.Data.SInt.Basic")] pub c_l_instmodisize "instModISize" = { obj(p_l_isize_mod_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulInt16", module = "Init.Data.SInt.Basic")] pub c_l_instmulint16 "instMulInt16" = { obj(p_l_int16_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulInt32", module = "Init.Data.SInt.Basic")] pub c_l_instmulint32 "instMulInt32" = { obj(p_l_int32_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulInt64", module = "Init.Data.SInt.Basic")] pub c_l_instmulint64 "instMulInt64" = { obj(p_l_int64_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulInt8", module = "Init.Data.SInt.Basic")] pub c_l_instmulint8 "instMulInt8" = { obj(p_l_int8_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulISize", module = "Init.Data.SInt.Basic")] pub c_l_instmulisize "instMulISize" = { obj(p_l_isize_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpInt16", module = "Init.Data.SInt.Basic")] pub c_l_instoropint16 "instOrOpInt16" = { obj(p_l_int16_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpInt32", module = "Init.Data.SInt.Basic")] pub c_l_instoropint32 "instOrOpInt32" = { obj(p_l_int32_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpInt64", module = "Init.Data.SInt.Basic")] pub c_l_instoropint64 "instOrOpInt64" = { obj(p_l_int64_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpInt8", module = "Init.Data.SInt.Basic")] pub c_l_instoropint8 "instOrOpInt8" = { obj(p_l_int8_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrOpISize", module = "Init.Data.SInt.Basic")] pub c_l_instoropisize "instOrOpISize" = { obj(p_l_isize_lor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowInt16Nat", module = "Init.Data.SInt.Basic")] pub c_l_instpowint16nat "instPowInt16Nat" = { obj(p_l_int16_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowInt32Nat", module = "Init.Data.SInt.Basic")] pub c_l_instpowint32nat "instPowInt32Nat" = { obj(p_l_int32_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowInt64Nat", module = "Init.Data.SInt.Basic")] pub c_l_instpowint64nat "instPowInt64Nat" = { obj(p_l_int64_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowInt8Nat", module = "Init.Data.SInt.Basic")] pub c_l_instpowint8nat "instPowInt8Nat" = { obj(p_l_int8_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instPowISizeNat", module = "Init.Data.SInt.Basic")] pub c_l_instpowisizenat "instPowISizeNat" = { obj(p_l_isize_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomInt16", module = "Init.Data.SInt.Basic")] pub c_l_instrepratomint16 "instReprAtomInt16" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomInt32", module = "Init.Data.SInt.Basic")] pub c_l_instrepratomint32 "instReprAtomInt32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomInt64", module = "Init.Data.SInt.Basic")] pub c_l_instrepratomint64 "instReprAtomInt64" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomInt8", module = "Init.Data.SInt.Basic")] pub c_l_instrepratomint8 "instReprAtomInt8" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomISize", module = "Init.Data.SInt.Basic")] pub c_l_instrepratomisize "instReprAtomISize" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprInt16", module = "Init.Data.SInt.Basic")] pub c_l_instreprint16 "instReprInt16" = { obj(p_l_instreprint16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprInt32", module = "Init.Data.SInt.Basic")] pub c_l_instreprint32 "instReprInt32" = { obj(p_l_instreprint32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprInt64", module = "Init.Data.SInt.Basic")] pub c_l_instreprint64 "instReprInt64" = { obj(p_l_instreprint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprInt8", module = "Init.Data.SInt.Basic")] pub c_l_instreprint8 "instReprInt8" = { obj(p_l_instreprint8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprISize", module = "Init.Data.SInt.Basic")] pub c_l_instreprisize "instReprISize" = { obj(p_l_instreprisize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftInt16", module = "Init.Data.SInt.Basic")] pub c_l_instshiftleftint16 "instShiftLeftInt16" = { obj(p_l_int16_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftInt32", module = "Init.Data.SInt.Basic")] pub c_l_instshiftleftint32 "instShiftLeftInt32" = { obj(p_l_int32_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftInt64", module = "Init.Data.SInt.Basic")] pub c_l_instshiftleftint64 "instShiftLeftInt64" = { obj(p_l_int64_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftInt8", module = "Init.Data.SInt.Basic")] pub c_l_instshiftleftint8 "instShiftLeftInt8" = { obj(p_l_int8_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftLeftISize", module = "Init.Data.SInt.Basic")] pub c_l_instshiftleftisize "instShiftLeftISize" = { obj(p_l_isize_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightInt16", module = "Init.Data.SInt.Basic")] pub c_l_instshiftrightint16 "instShiftRightInt16" = { obj(p_l_int16_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightInt32", module = "Init.Data.SInt.Basic")] pub c_l_instshiftrightint32 "instShiftRightInt32" = { obj(p_l_int32_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightInt64", module = "Init.Data.SInt.Basic")] pub c_l_instshiftrightint64 "instShiftRightInt64" = { obj(p_l_int64_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightInt8", module = "Init.Data.SInt.Basic")] pub c_l_instshiftrightint8 "instShiftRightInt8" = { obj(p_l_int8_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instShiftRightISize", module = "Init.Data.SInt.Basic")] pub c_l_instshiftrightisize "instShiftRightISize" = { obj(p_l_isize_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubInt16", module = "Init.Data.SInt.Basic")] pub c_l_instsubint16 "instSubInt16" = { obj(p_l_int16_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubInt32", module = "Init.Data.SInt.Basic")] pub c_l_instsubint32 "instSubInt32" = { obj(p_l_int32_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubInt64", module = "Init.Data.SInt.Basic")] pub c_l_instsubint64 "instSubInt64" = { obj(p_l_int64_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubInt8", module = "Init.Data.SInt.Basic")] pub c_l_instsubint8 "instSubInt8" = { obj(p_l_int8_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubISize", module = "Init.Data.SInt.Basic")] pub c_l_instsubisize "instSubISize" = { obj(p_l_isize_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringInt16", module = "Init.Data.SInt.Basic")] pub c_l_insttostringint16 "instToStringInt16" = { obj(p_l_insttostringint16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringInt32", module = "Init.Data.SInt.Basic")] pub c_l_insttostringint32 "instToStringInt32" = { obj(p_l_insttostringint32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringInt64", module = "Init.Data.SInt.Basic")] pub c_l_insttostringint64 "instToStringInt64" = { obj(p_l_insttostringint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringInt8", module = "Init.Data.SInt.Basic")] pub c_l_insttostringint8 "instToStringInt8" = { obj(p_l_insttostringint8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringISize", module = "Init.Data.SInt.Basic")] pub c_l_insttostringisize "instToStringISize" = { obj(p_l_insttostringisize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpInt16", module = "Init.Data.SInt.Basic")] pub c_l_instxoropint16 "instXorOpInt16" = { obj(p_l_int16_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpInt32", module = "Init.Data.SInt.Basic")] pub c_l_instxoropint32 "instXorOpInt32" = { obj(p_l_int32_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpInt64", module = "Init.Data.SInt.Basic")] pub c_l_instxoropint64 "instXorOpInt64" = { obj(p_l_int64_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpInt8", module = "Init.Data.SInt.Basic")] pub c_l_instxoropint8 "instXorOpInt8" = { obj(p_l_int8_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instXorOpISize", module = "Init.Data.SInt.Basic")] pub c_l_instxoropisize "instXorOpISize" = { obj(p_l_isize_xor_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int16.instNeg", module = "Init.Data.SInt.Basic")] pub c_l_int16_instneg "Int16.instNeg" = { obj(p_l_int16_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int16.instOrd", module = "Init.Data.Ord.SInt")] pub c_l_int16_instord "Int16.instOrd" = { obj(p_l_int16_instord_lam_0_boxed_0()) } }
    /// `Int16.maxValue`
    #[lean_obj::lean_export("Int16.maxValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_int16_maxvalue() -> u16 {
        let v604_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(32767));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v604_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u16
    }
    /// `Int16.minValue`
    #[lean_obj::lean_export("Int16.minValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_int16_minvalue() -> u16 {
        let v605_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(32768));
        let v606_x_1 = ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v605_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u16;
        f_lean_int16_neg(v606_x_1)
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int16.size", module = "Init.Data.SInt.Basic")] pub c_l_int16_size "Int16.size" = { nat(65536) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int32.instNeg", module = "Init.Data.SInt.Basic")] pub c_l_int32_instneg "Int32.instNeg" = { obj(p_l_int32_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int32.instOrd", module = "Init.Data.Ord.SInt")] pub c_l_int32_instord "Int32.instOrd" = { obj(p_l_int32_instord_lam_0_boxed_0()) } }
    /// `Int32.maxValue`
    #[lean_obj::lean_export("Int32.maxValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_int32_maxvalue() -> u32 {
        let v609_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(2147483647));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v609_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u32
    }
    /// `Int32.minValue`
    #[lean_obj::lean_export("Int32.minValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_int32_minvalue() -> u32 {
        let v610_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(2147483648));
        let v611_x_1 = ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v610_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u32;
        f_lean_int32_neg(v611_x_1)
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int32.size", module = "Init.Data.SInt.Basic")] pub c_l_int32_size "Int32.size" = { nat(4294967296) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int64.instNeg", module = "Init.Data.SInt.Basic")] pub c_l_int64_instneg "Int64.instNeg" = { obj(p_l_int64_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int64.instOrd", module = "Init.Data.Ord.SInt")] pub c_l_int64_instord "Int64.instOrd" = { obj(p_l_int64_instord_lam_0_boxed_0()) } }
    /// `Int64.maxValue`
    #[lean_obj::lean_export("Int64.maxValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_int64_maxvalue() -> u64 {
        let v614_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(9223372036854775807));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v614_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u64
    }
    /// `Int64.minValue`
    #[lean_obj::lean_export("Int64.minValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_int64_minvalue() -> u64 {
        let v616_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(9223372036854775808));
        let v617_x_1 = ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v616_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u64;
        f_lean_int64_neg(v617_x_1)
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int64.size", module = "Init.Data.SInt.Basic")] pub c_l_int64_size "Int64.size" = { obj(lean_obj::Nat::from_limbs(&[0, 1])) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int8.instNeg", module = "Init.Data.SInt.Basic")] pub c_l_int8_instneg "Int8.instNeg" = { obj(p_l_int8_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int8.instOrd", module = "Init.Data.Ord.SInt")] pub c_l_int8_instord "Int8.instOrd" = { obj(p_l_int8_instord_lam_0_boxed_0()) } }
    /// `Int8.maxValue`
    #[lean_obj::lean_export("Int8.maxValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_int8_maxvalue() -> u8 {
        let v621_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(127));
        ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v621_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u8
    }
    /// `Int8.minValue`
    #[lean_obj::lean_export("Int8.minValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_int8_minvalue() -> u8 {
        let v622_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(128));
        let v623_x_1 = ({
            let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v622_x_1);
            n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
        }) as u8;
        f_lean_int8_neg(v623_x_1)
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int8.size", module = "Init.Data.SInt.Basic")] pub c_l_int8_size "Int8.size" = { nat(256) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ISize.instNeg", module = "Init.Data.SInt.Basic")] pub c_l_isize_instneg "ISize.instNeg" = { obj(p_l_isize_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ISize.instOrd", module = "Init.Data.Ord.SInt")] pub c_l_isize_instord "ISize.instOrd" = { obj(p_l_isize_instord_lam_0_boxed_0()) } }
    /// `ISize.maxValue`
    #[lean_obj::lean_export("ISize.maxValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_isize_maxvalue() -> usize {
        let v688_x_1 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(1));
        let v689_x_1 = f_lean_nat_to_int(v688_x_1.clone());
        let v689_x_2 = c_l_isize_maxvalue_closed_2();
        let v690_x_1 = f_lean_int_sub(&v689_x_2, &v689_x_1);
        f_lean_isize_of_int(&v690_x_1)
    }
    lean_obj::lean_const! { pub(crate) c_l_isize_maxvalue_closed_2 "ISize.maxValue._closed_2" = {
        let v687_x_1 = nat(1);
        let v687_x_2 = G_L_SYSTEM_PLATFORM_NUMBITS.get().clone();
        let x_1 = f_lean_nat_sub(&v687_x_2, &v687_x_1);
        let v686_x_1 = nat(2);
        let x_2 = f_lean_nat_to_int(v686_x_1.clone());
        f_l_int_pow(&x_2, &x_1)
    } }
    /// `ISize.minValue`
    #[lean_obj::lean_export("ISize.minValue", module = "Init.Data.SInt.Basic")]
    pub fn c_l_isize_minvalue() -> usize {
        let v691_x_1 = c_l_isize_maxvalue_closed_2();
        let v692_x_1 = f_lean_int_neg(&v691_x_1);
        f_lean_isize_of_int(&v692_x_1)
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("ISize.size", module = "Init.Data.SInt.Basic")] pub c_l_isize_size "ISize.size" = { let v693_x_1 = G_L_SYSTEM_PLATFORM_NUMBITS.get().clone(); let v693_x_2 = nat(2); f_lean_nat_pow(&v693_x_2, &v693_x_1) } }
}
