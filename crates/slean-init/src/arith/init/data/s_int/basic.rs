//! `Init.Data.SInt.Basic` (src/Init/Data/SInt/Basic.lean, Lean v4.36.0): powers of fixed-width
//! signed integers, on their two's complement bits (as lean-calls passes them).
//!
//! `IntN.pow x n` is `n` wrapping multiplications, like `UIntN.pow` (lean4#7887); on the bits
//! that is the unsigned wrapped power, computed by squaring.

use crate::arith::init::data::u_int::basic::wrapping_pow;
use lean_obj::{Nat, Value};

/// `Int8.pow x n`.
pub fn int8_pow(x: u8, n: &Nat) -> u8 {
    wrapping_pow(x, n, 1, u8::wrapping_mul)
}

/// `Int16.pow x n`.
pub fn int16_pow(x: u16, n: &Nat) -> u16 {
    wrapping_pow(x, n, 1, u16::wrapping_mul)
}

/// `Int32.pow x n`.
pub fn int32_pow(x: u32, n: &Nat) -> u32 {
    wrapping_pow(x, n, 1, u32::wrapping_mul)
}

/// `Int64.pow x n`.
pub fn int64_pow(x: u64, n: &Nat) -> u64 {
    wrapping_pow(x, n, 1, u64::wrapping_mul)
}

/// `ISize.pow x n`.
pub fn i_size_pow(x: usize, n: &Nat) -> usize {
    wrapping_pow(x, n, 1, usize::wrapping_mul)
}

/// `instToStringInt8`'s function: `toString i.toInt`, the decimal of the signed byte.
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
pub fn inst_hashable_int64_lam(i: u64) -> u64 {
    i
}

/// `instToStringInt16`'s `toString` (`_lam_0`).
pub fn inst_to_string_int16_lam(i: u16) -> lean_obj::Obj {
    signed_to_string(i as i16 as i64)
}

/// `instToStringInt32`'s `toString` (`_lam_0`).
pub fn inst_to_string_int32_lam(i: u32) -> lean_obj::Obj {
    signed_to_string(i as i32 as i64)
}

/// `instToStringInt64`'s `toString` (`_lam_0`).
pub fn inst_to_string_int64_lam(i: u64) -> lean_obj::Obj {
    signed_to_string(i as i64)
}

/// `instToStringISize`'s `toString` (`_lam_0`).
pub fn inst_to_string_isize_lam(i: usize) -> lean_obj::Obj {
    signed_to_string(i as isize as i64)
}

/// `instReprInt8`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_int8_lam(i: u8, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as i8 as i64, prec)
}

/// `instReprInt16`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_int16_lam(i: u16, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as i16 as i64, prec)
}

/// `instReprInt32`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_int32_lam(i: u32, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as i32 as i64, prec)
}

/// `instReprInt64`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_int64_lam(i: u64, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as i64, prec)
}

/// `instReprISize`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_isize_lam(i: usize, prec: &lean_obj::Obj) -> lean_obj::Obj {
    signed_repr(i as isize as i64, prec)
}
