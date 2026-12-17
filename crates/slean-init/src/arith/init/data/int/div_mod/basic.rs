//! `Init.Data.Int.DivMod.Basic` (src/Init/Data/Int/DivMod/Basic.lean, Lean v4.36.0): the
//! flooring division and modulus and the balanced modulus and division.

use crate::arith::num::{int, nat, of_nat, sign, sub_nat_nat};
use lean_obj::{Int, Nat};
use std::cmp::Ordering;

/// `Int.fdiv a b`: division rounding toward negative infinity, `a / 0 = 0`.
#[lean_obj::lean_export("Int.fdiv", boxed)]
pub fn fdiv(a: &Int, b: &Int) -> Int {
    // `| 0, _ => 0 | ofNat m, ofNat n => ofNat (m / n) | ofNat (m+1), -[n+1] => -[m / (n+1) +1]
    //  | -[_+1], 0 => 0 | -[m+1], ofNat (n+1) => -[m / (n+1) +1]
    //  | -[m+1], -[n+1] => ofNat ((m+1) / (n+1))`
    match (sign(a), sign(b)) {
        (Ordering::Equal, _) => int(0),
        (Ordering::Greater, Ordering::Less) => {
            // `-[m / (n+1) +1]` with `a = m + 1`, `b = -(n + 1)`.
            let m = a.to_nat().sub(&nat(1));
            negsucc(&m.div(&b.nat_abs()))
        }
        (Ordering::Greater, _) => of_nat(&a.to_nat().div(&b.to_nat())),
        (Ordering::Less, Ordering::Equal) => int(0),
        (Ordering::Less, Ordering::Greater) => {
            // `-[m / (n+1) +1]` with `a = -(m + 1)`, `b = n + 1`.
            let m = a.nat_abs().sub(&nat(1));
            negsucc(&m.div(&b.to_nat()))
        }
        (Ordering::Less, Ordering::Less) => of_nat(&a.nat_abs().div(&b.nat_abs())),
    }
}

/// `Int.negSucc n`: `-(n + 1)`.
fn negsucc(n: &Nat) -> Int {
    of_nat(&n.add(&nat(1))).neg()
}

/// `Int.fmod a b`: the modulus of [`fdiv`], with the sign of `b`.
#[lean_obj::lean_export("Int.fmod", boxed)]
pub fn fmod(a: &Int, b: &Int) -> Int {
    // `| 0, _ => 0 | ofNat m, ofNat n => ofNat (m % n)
    //  | ofNat (m+1), -[n+1] => subNatNat (m % (n+1)) n
    //  | -[m+1], ofNat n => subNatNat n ((m % n) + 1)
    //  | -[m+1], -[n+1] => -ofNat ((m+1) % (n+1))`
    match (sign(a), sign(b)) {
        (Ordering::Equal, _) => int(0),
        (Ordering::Greater, Ordering::Less) => {
            let m = a.to_nat().sub(&nat(1));
            let n = b.nat_abs().sub(&nat(1));
            sub_nat_nat(&m.modulo(&n.add(&nat(1))), &n)
        }
        (Ordering::Greater, _) => of_nat(&a.to_nat().modulo(&b.to_nat())),
        (Ordering::Less, Ordering::Less) => of_nat(&a.nat_abs().modulo(&b.nat_abs())).neg(),
        (Ordering::Less, _) => {
            let m = a.nat_abs().sub(&nat(1));
            let n = b.to_nat();
            sub_nat_nat(&n, &m.modulo(&n).add(&nat(1)))
        }
    }
}

/// `Int.bmod x m`: `x % m` moved to `[-m / 2, m / 2)`: `r := x % m`, `r` if `r < (m + 1) / 2`,
/// else `r - m` (`%` Euclidean).
#[lean_obj::lean_export("Int.bmod", boxed)]
pub fn bmod(x: &Int, m: Nat) -> Int {
    let mi = of_nat(&m);
    let r = x.emod(&mi);
    let half = of_nat(&m.add(&nat(1)).div(&nat(2)));
    if r < half { r } else { r.sub(&mi) }
}

/// `Int.bdiv x m`: the quotient matching [`bmod`]: `0` if `m = 0`, else `x / m`, plus 1 when
/// `bmod` moved the remainder down (`/` and `%` Euclidean).
#[lean_obj::lean_export("Int.bdiv", boxed)]
pub fn bdiv(x: &Int, m: Nat) -> Int {
    if m.is_zero() {
        return int(0);
    }
    let mi = of_nat(&m);
    let q = x.ediv(&mi);
    let r = x.emod(&mi);
    let half = of_nat(&m.add(&nat(1)).div(&nat(2)));
    if r < half { q } else { q.add(&int(1)) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: the flooring and balanced divisions agree with their definitions on every
    /// pair of small integers.
    #[test]
    fn flooring_and_balanced_divisions_follow_their_definitions() {
        for a in -30i64..=30 {
            for b in -12i64..=12 {
                let floor = if b == 0 {
                    0
                } else {
                    (a as f64 / b as f64).floor() as i64
                };
                assert_eq!(fdiv(&int(a), &int(b)).to_i64(), Some(floor), "fdiv {a} {b}");
                let modulus = if b == 0 { a } else { a - b * floor };
                assert_eq!(
                    fmod(&int(a), &int(b)).to_i64(),
                    Some(modulus),
                    "fmod {a} {b}"
                );
            }
            for m in 0u64..=9 {
                let mi = m as i64;
                let r = if m == 0 { a } else { a.rem_euclid(mi) };
                let half = (mi + 1) / 2;
                let bm = if r < half { r } else { r - mi };
                assert_eq!(bmod(&int(a), nat(m)).to_i64(), Some(bm), "bmod {a} {m}");
                let q = if m == 0 { 0 } else { a.div_euclid(mi) };
                let bd = if m == 0 {
                    0
                } else if r < half {
                    q
                } else {
                    q + 1
                };
                assert_eq!(bdiv(&int(a), nat(m)).to_i64(), Some(bd), "bdiv {a} {m}");
            }
        }
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_int_ediv_boxed_0() -> lean_obj::closure::Closure = "l_Int_ediv___boxed" / 2;
        pap fn p_l_int_emod_boxed_0() -> lean_obj::closure::Closure = "l_Int_emod___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instDiv", module = "Init.Data.Int.DivMod.Basic")] pub c_l_int_instdiv "Int.instDiv" = { obj(p_l_int_ediv_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instMod", module = "Init.Data.Int.DivMod.Basic")] pub c_l_int_instmod "Int.instMod" = { obj(p_l_int_emod_boxed_0()) } }
}
