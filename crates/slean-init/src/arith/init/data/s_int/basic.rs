//! `Init.Data.SInt.Basic` (src/Init/Data/SInt/Basic.lean, Lean v4.36.0): powers of fixed-width
//! signed integers, on their two's complement bits (as lean-calls passes them).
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
