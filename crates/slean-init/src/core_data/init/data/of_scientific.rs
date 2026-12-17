//! Init/Data/OfScientific.lean (Lean 4, Apache 2.0) (spec 002 FR29): `Float.ofScientific`,
//! `Float32.ofScientific`, and `Float.ofNat`/`Float32.ofNat` (`@[export lean_float_of_nat]`,
//! `@[export lean_float32_of_nat]`).
//!
//! Lean computes `m * 10^±e` exactly when `m` and `10^e` are exactly representable (one IEEE
//! multiplication or division) and through its float model otherwise
//! (`Float.Model.UnpackedFloat.ofScientific`: the exact product or quotient, rounded once to
//! nearest, ties to even, after two range checks). Either way the result is the float nearest to
//! the exact decimal value, ties to even, which is also what Rust's decimal parser returns
//! (correctly rounded, IEEE 754 `roundTiesToEven`).

use lean_obj::Nat;

/// `Nat.log2 m` (`m > 0`).
fn log2(m: &Nat) -> u64 {
    match m.limbs() {
        Some(l) => (l.len() as u64 - 1) * 64 + u64::from(63 - l[l.len() - 1].leading_zeros()),
        None => u64::from(63 - m.to_u64().expect("a small number").leading_zeros()),
    }
}

/// The float nearest to `m * 10^(if s then -e else e)` (ties to even) in a format with
/// `exponent_bits` exponent bits: `+0` for `m = 0`, then `UnpackedFloat.ofScientific`'s range
/// checks (`e > 2^exponentBits` overflows to `+∞`, `e < -(2^exponentBits + m.log2)` underflows to
/// `+0`), then the decimal parsed.
fn of_scientific<T: std::str::FromStr>(
    m: &Nat,
    s: bool,
    e: &Nat,
    exponent_bits: u32,
    inf: T,
    zero: T,
) -> T {
    if m.is_zero() {
        return zero;
    }
    let bound = 1u128 << exponent_bits;
    let e = match e.to_u64() {
        Some(e) if !s && u128::from(e) <= bound => e,
        Some(e) if s && u128::from(e) <= bound + u128::from(log2(m)) => e,
        _ if s => return zero,
        _ => return inf,
    };
    let sign = if s { "-" } else { "" };
    format!("{m}e{sign}{e}")
        .parse()
        .ok()
        .expect("a decimal number")
}

/// `Float.ofScientific m s e`: the double nearest to `m * 10^(if s then -e else e)`.
#[lean_obj::lean_export("Float.ofScientific", boxed)]
pub fn float_of_scientific(m: Nat, s: bool, e: Nat) -> f64 {
    of_scientific(&m, s, &e, 11, f64::INFINITY, 0.0)
}

/// `Float32.ofScientific m s e`: the single nearest to `m * 10^(if s then -e else e)`.
#[lean_obj::lean_export("Float32.ofScientific", boxed)]
pub fn float32_of_scientific(m: Nat, s: bool, e: Nat) -> f32 {
    of_scientific(&m, s, &e, 8, f32::INFINITY, 0.0)
}

/// `Float.ofNat n` (`lean_float_of_nat`): `OfScientific.ofScientific n false 0`.
#[lean_obj::lean_export("Float.ofNat", symbol = "lean_float_of_nat", boxed)]
pub fn float_of_nat(n: Nat) -> f64 {
    float_of_scientific(n, false, Nat::small(0))
}

/// `Float32.ofNat n` (`lean_float32_of_nat`): `OfScientific.ofScientific n false 0`.
#[lean_obj::lean_export("Float32.ofNat", symbol = "lean_float32_of_nat", boxed)]
pub fn float32_of_nat(n: Nat) -> f32 {
    float32_of_scientific(n, false, Nat::small(0))
}
