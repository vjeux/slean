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
