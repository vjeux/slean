//! `Init.Data.Nat.ExtendedGcd` (src/Init/Data/Nat/ExtendedGcd.lean, Lean v4.37.0; Copyright Lean
//! FRO, Apache 2.0): the Lean implementation the runtime's `lean_nat_extended_gcd` falls back to
//! (object.cpp, where GMP's `mpz_gcdext` does not answer), exported as
//! `lean_nat_extended_gcd_fallback` for it and for compiled code that names it.

use lean_obj::{Nat, Value as _};
use lean_types::init::data::nat::extended_gcd::ExtendedGcdResult;

/// `extendedGcdFallback a b := extendedGcd.go a 1 0 b 0 1` (private, `@[export
/// lean_nat_extended_gcd_fallback]`, both arguments owned): the extended Euclidean algorithm of
/// `Nat.extendedGcd`'s Lean definition, slean-rt's `nat::extended_gcd`.
#[lean_obj::lean_export(
    "_private.Init.Data.Nat.ExtendedGcd.0.Nat.extendedGcdFallback",
    symbol = "lean_nat_extended_gcd_fallback"
)]
pub fn extended_gcd_fallback(a: Nat, b: Nat) -> ExtendedGcdResult {
    ExtendedGcdResult::from_obj(slean_rt::nat::extended_gcd(&a, &b))
}
