//! `Nat` and `Int` arithmetic on [`lean_abi::Nat`] and [`lean_abi::Int`] values, through the
//! runtime's functions (Lean's `Nat`/`Int` instances: `Init/Prelude.lean`, `Init/Data/Int`).

use lean_abi::{Handle, Int, Nat};
use slean_rt::lean::*;
use std::cmp::Ordering;

fn nat(o: *mut lean_object) -> Nat {
    unsafe { Nat::from_raw(o) }
}

fn int(o: *mut lean_object) -> Int {
    unsafe { Int::from_raw(o) }
}

pub fn nat_of(n: usize) -> Nat {
    nat(unsafe { lean_usize_to_nat(n) })
}

pub fn int_of(n: i64) -> Int {
    int(unsafe { lean_int64_to_int(n) })
}

/// `compare a b` on `Nat`.
pub fn nat_cmp(a: &Nat, b: &Nat) -> Ordering {
    unsafe {
        if lean_nat_dec_eq(a.as_raw(), b.as_raw()) != 0 {
            Ordering::Equal
        } else if lean_nat_dec_lt(a.as_raw(), b.as_raw()) != 0 {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }
}

pub fn nat_eq(a: &Nat, b: &Nat) -> bool {
    unsafe { lean_nat_dec_eq(a.as_raw(), b.as_raw()) != 0 }
}

pub fn nat_le(a: &Nat, b: &Nat) -> bool {
    unsafe { lean_nat_dec_le(a.as_raw(), b.as_raw()) != 0 }
}

/// `max a b` on `Nat` (Lean's `max`: `if a ≤ b then b else a`).
pub fn nat_max(a: &Nat, b: &Nat) -> Nat {
    if nat_le(a, b) { b.clone() } else { a.clone() }
}

/// Truncated subtraction.
pub fn nat_sub(a: &Nat, b: &Nat) -> Nat {
    nat(unsafe { lean_nat_sub(a.as_raw(), b.as_raw()) })
}

pub fn nat_add(a: &Nat, b: &Nat) -> Nat {
    nat(unsafe { lean_nat_add(a.as_raw(), b.as_raw()) })
}

pub fn nat_is_zero(a: &Nat) -> bool {
    a.0.is_scalar() && a.0.unbox() == 0
}

pub fn nat_gcd(a: &Nat, b: &Nat) -> Nat {
    nat(unsafe { lean_nat_gcd(a.as_raw(), b.as_raw()) })
}

/// `↑n` (`Int.ofNat`).
pub fn nat_to_int(a: &Nat) -> Int {
    int(unsafe { lean_nat_to_int(a.clone().into_raw()) })
}

/// `Int.natAbs`.
pub fn int_nat_abs(a: &Int) -> Nat {
    nat(unsafe { lean_nat_abs(a.as_raw()) })
}

pub fn int_eq(a: &Int, b: &Int) -> bool {
    unsafe { lean_int_dec_eq(a.as_raw(), b.as_raw()) != 0 }
}

pub fn int_eq_i64(a: &Int, b: i64) -> bool {
    int_eq(a, &int_of(b))
}

pub fn int_neg(a: &Int) -> Int {
    int(unsafe { lean_int_neg(a.as_raw()) })
}

/// `a / b` on `Int` (`Int.ediv`).
pub fn int_ediv(a: &Int, b: &Int) -> Int {
    int(unsafe { lean_int_ediv(a.as_raw(), b.as_raw()) })
}
