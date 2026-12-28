//! `Init.Data.Int.Linear` (src/Init/Data/Int/Linear.lean, Lean v4.37.0): the linear integer
//! polynomials of `omega`'s and `grind`'s certificates (`Int.Internal.Linear.Poly`: monomials
//! `k * x_v` by decreasing variable, then a constant) and their normalization.
//!
//! Lean's definitions recurse along the polynomial; the ports walk it in a loop and rebuild the
//! cells they change, front to back, so a long polynomial needs no deep stack. The results are the
//! same trees (a tail Lean returns unchanged is shared, as Lean shares it).

use crate::arith::num::{int, is_zero, of_nat, sign};
use lean_obj::{Int, Nat};
use lean_types::init::data::int::linear::{Expr, ExprView, Poly, PolyApi, PolyView};
use std::cmp::Ordering;

/// One monomial `k * x_v` of a polynomial.
struct Mono {
    k: Int,
    v: Nat,
}

/// `Poly.add k v (Poly.add ... tail)`: the monomials `ms` in order in front of `tail`.
fn prepend(ms: Vec<Mono>, tail: Poly) -> Poly {
    ms.into_iter()
        .rev()
        .fold(tail, |p, m| Poly::add(m.k, m.v, p))
}

/// The monomials of `p` and its constant.
fn split(p: &Poly) -> (Vec<Mono>, Int) {
    let mut ms = Vec::new();
    let mut p = p;
    loop {
        match p.view() {
            PolyView::Num { k } => return (ms, k.clone()),
            PolyView::Add { k, v, p: rest } => {
                ms.push(Mono {
                    k: k.clone(),
                    v: v.clone(),
                });
                p = rest;
            }
            PolyView::_Phantom(n, _) => match n {},
        }
    }
}

/// `Poly.addConst p k`: `k` added to the constant at the end of `p`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.addConst", boxed)]
pub fn add_const(p: Poly, k: &Int) -> Poly {
    let (ms, c) = split(&p);
    // `.num k' => .num (k + k')`.
    prepend(ms, Poly::num(k.add(&c)))
}

/// `Poly.insert k v p`: the monomial `k * x_v` merged into `p` in place: before the first
/// monomial with a smaller variable, or added to the coefficient of `x_v` (the monomial dropped
/// when the sum is 0).
#[lean_obj::lean_export("Int.Internal.Linear.Poly.insert")]
pub fn insert(k: Int, v: Nat, p: Poly) -> Poly {
    let mut front = Vec::new();
    let mut p = p;
    loop {
        let next = match p.view() {
            // `.num k' => .add k v (.num k')`.
            PolyView::Num { .. } => return prepend(front, Poly::add(k, v, p.clone())),
            PolyView::Add {
                k: k2,
                v: v2,
                p: rest,
            } => {
                if *v2 < v {
                    // `Nat.blt v' v`: the monomial goes first.
                    return prepend(front, Poly::add(k, v, p.clone()));
                }
                if *v2 == v {
                    let sum = k.add(k2);
                    let rest = rest.clone();
                    return if is_zero(&sum) {
                        prepend(front, rest)
                    } else {
                        prepend(front, Poly::add(sum, v2.clone(), rest))
                    };
                }
                front.push(Mono {
                    k: k2.clone(),
                    v: v2.clone(),
                });
                rest.clone()
            }
            PolyView::_Phantom(n, _) => match n {},
        };
        p = next;
    }
}

/// `Poly.norm p`: the monomials inserted from the last to the first into the constant
/// (`.add k v p => (norm p).insert k v`).
#[lean_obj::lean_export("Int.Internal.Linear.Poly.norm")]
pub fn poly_norm(p: Poly) -> Poly {
    let (ms, c) = split(&p);
    ms.into_iter()
        .rev()
        .fold(Poly::num(c), |acc, m| insert(m.k, m.v, acc))
}

/// `Poly.append p₁ p₂`: the monomials of `p₁`, then `p₂` with `p₁`'s constant added.
fn append(p1: &Poly, p2: Poly) -> Poly {
    let (ms, c) = split(p1);
    prepend(ms, add_const(p2, &c))
}

/// `Poly.combine' fuel p₁ p₂`: the sum of two normalized polynomials, merging by decreasing
/// variable and dropping monomials that cancel; when the fuel runs out, the rest appended.
fn combine_prime(fuel: u64, p1: Poly, p2: Poly) -> Poly {
    let mut out = Vec::new();
    let (mut p1, mut p2, mut fuel) = (p1, p2, fuel);
    loop {
        if fuel == 0 {
            return prepend(out, append(&p1, p2));
        }
        fuel -= 1;
        let (n1, n2) = match (p1.view(), p2.view()) {
            (PolyView::Num { k: k1 }, PolyView::Num { k: k2 }) => {
                return prepend(out, Poly::num(k1.add(k2)));
            }
            (PolyView::Num { .. }, PolyView::Add { k: a, v: x, p }) => {
                out.push(Mono {
                    k: a.clone(),
                    v: x.clone(),
                });
                (p1.clone(), p.clone())
            }
            (PolyView::Add { k: a, v: x, p }, PolyView::Num { .. }) => {
                out.push(Mono {
                    k: a.clone(),
                    v: x.clone(),
                });
                (p.clone(), p2.clone())
            }
            (
                PolyView::Add {
                    k: a1,
                    v: x1,
                    p: r1,
                },
                PolyView::Add {
                    k: a2,
                    v: x2,
                    p: r2,
                },
            ) => {
                if x1 == x2 {
                    let a = a1.add(a2);
                    if !is_zero(&a) {
                        out.push(Mono {
                            k: a,
                            v: x1.clone(),
                        });
                    }
                    (r1.clone(), r2.clone())
                } else if x2 < x1 {
                    out.push(Mono {
                        k: a1.clone(),
                        v: x1.clone(),
                    });
                    (r1.clone(), p2.clone())
                } else {
                    out.push(Mono {
                        k: a2.clone(),
                        v: x2.clone(),
                    });
                    (p1.clone(), r2.clone())
                }
            }
            (PolyView::_Phantom(n, _), _) | (_, PolyView::_Phantom(n, _)) => match n {},
        };
        p1 = n1;
        p2 = n2;
    }
}

/// `hugeFuel`.
const HUGE_FUEL: u64 = 100_000_000;

/// `Poly.combine p₁ p₂`: `combine' hugeFuel p₁ p₂`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.combine")]
pub fn combine(p1: Poly, p2: Poly) -> Poly {
    combine_prime(HUGE_FUEL, p1, p2)
}

/// `Expr.toPoly'.go coeff e p`: `e`'s monomials, times `coeff`, consed onto `p` (`go coeff a ∘
/// go coeff b` for a sum: `b` first, then `a` in front).
fn to_poly_go(coeff: &Int, e: &Expr, p: Poly) -> Poly {
    match e.view() {
        ExprView::Num { v: k } => {
            if is_zero(k) {
                p
            } else {
                add_const(p, &coeff.mul(k))
            }
        }
        ExprView::Var { i } => Poly::add(coeff.clone(), i.clone(), p),
        ExprView::Add { a, b } => {
            let p = to_poly_go(coeff, b, p);
            to_poly_go(coeff, a, p)
        }
        ExprView::Sub { a, b } => {
            let p = to_poly_go(&coeff.neg(), b, p);
            to_poly_go(coeff, a, p)
        }
        ExprView::MulL { k, a } | ExprView::MulR { a, k } => {
            if is_zero(k) {
                p
            } else {
                to_poly_go(&coeff.mul(k), a, p)
            }
        }
        ExprView::Neg { a } => to_poly_go(&coeff.neg(), a, p),
        ExprView::_Phantom(n, _) => match n {},
    }
}

/// `Expr.toPoly' e`: `go 1 e (.num 0)`.
fn to_poly_prime(e: &Expr) -> Poly {
    to_poly_go(&int(1), e, Poly::num(int(0)))
}

/// `Expr.norm e`: `e.toPoly'.norm`.
#[lean_obj::lean_export("Int.Internal.Linear.Expr.norm", boxed)]
pub fn expr_norm(e: &Expr) -> Poly {
    poly_norm(to_poly_prime(e))
}

/// `cdiv a b`: `-((-a) / b)`, the ceiling of `a / b` (`/` Euclidean).
#[lean_obj::lean_export("Int.Internal.Linear.cdiv", boxed)]
pub fn cdiv(a: &Int, b: &Int) -> Int {
    a.neg().ediv(b).neg()
}

/// `cmod a b`: `-((-a) % b)`, the remainder matching [`cdiv`] (`%` Euclidean).
#[lean_obj::lean_export("Int.Internal.Linear.cmod", boxed)]
pub fn cmod(a: &Int, b: &Int) -> Int {
    a.neg().emod(b).neg()
}

/// `Poly.bmodCoeffs m p` (new in Lean v4.37): every coefficient and the constant reduced modulo
/// `m` with balanced residues (`Int.bmod`), the monomials whose coefficient becomes `0` dropped.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.bmodCoeffs")]
pub fn bmod_coeffs(m: Nat, p: Poly) -> Poly {
    use crate::arith::init::data::int::div_mod::basic::bmod;
    let (ms, c) = split(&p);
    let ms = ms
        .into_iter()
        .filter_map(|mono| {
            let k = bmod(&mono.k, m.clone());
            (!is_zero(&k)).then_some(Mono { k, v: mono.v })
        })
        .collect();
    prepend(ms, Poly::num(bmod(&c, m.clone())))
}

/// `Poly.getConst p`: the constant at the end of `p`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.getConst", boxed)]
pub fn get_const(p: &Poly) -> Int {
    split(p).1
}

/// `Poly.div k p`: every coefficient divided by `k`, the constant by [`cdiv`].
#[lean_obj::lean_export("Int.Internal.Linear.Poly.div", boxed)]
pub fn div(k: &Int, p: Poly) -> Poly {
    let (ms, c) = split(&p);
    let ms = ms
        .into_iter()
        .map(|m| Mono {
            k: m.k.ediv(k),
            v: m.v,
        })
        .collect();
    prepend(ms, Poly::num(cdiv(&c, k)))
}

/// `Poly.mul' p k`: every coefficient and the constant times `k`.
fn mul_prime(p: &Poly, k: &Int) -> Poly {
    let (ms, c) = split(p);
    let ms = ms
        .into_iter()
        .map(|m| Mono {
            k: k.mul(&m.k),
            v: m.v,
        })
        .collect();
    prepend(ms, Poly::num(k.mul(&c)))
}

/// `Poly.mul p k`: `.num 0` if `k = 0`, else `p.mul' k`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.mul", boxed)]
pub fn mul(p: Poly, k: &Int) -> Poly {
    if is_zero(k) {
        Poly::num(int(0))
    } else {
        mul_prime(&p, k)
    }
}

/// The constant of a polynomial without monomials.
fn constant(p: &Poly) -> Option<&Int> {
    match p.view() {
        PolyView::Num { k } => Some(k),
        PolyView::Add { .. } => None,
        PolyView::_Phantom(n, _) => match n {},
    }
}

/// `Poly.isUnsatEq p`: `.num k => k != 0`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isUnsatEq", boxed)]
pub fn is_unsat_eq(p: &Poly) -> bool {
    constant(p).is_some_and(|k| !is_zero(k))
}

/// `Poly.isValidEq p`: `.num k => k == 0`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isValidEq", boxed)]
pub fn is_valid_eq(p: &Poly) -> bool {
    constant(p).is_some_and(is_zero)
}

/// `Poly.isUnsatLe p`: `.num k => k > 0`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isUnsatLe", boxed)]
pub fn is_unsat_le(p: &Poly) -> bool {
    constant(p).is_some_and(|k| sign(k) == Ordering::Greater)
}

/// `Poly.isValidLe p`: `.num k => k ≤ 0`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isValidLe", boxed)]
pub fn is_valid_le(p: &Poly) -> bool {
    constant(p).is_some_and(|k| sign(k) != Ordering::Greater)
}

/// `Poly.isUnsatDiseq p`: `.num 0 => true`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isUnsatDiseq", boxed)]
pub fn is_unsat_diseq(p: &Poly) -> bool {
    constant(p).is_some_and(is_zero)
}

/// `gcd a b` (private to Int/Linear.lean): `Int.ofNat (Int.gcd a b)`.
fn gcd(a: &Int, b: &Int) -> Int {
    of_nat(&a.gcd(b))
}

/// `Poly.gcdCoeffs p k`: the gcd of `k` and every coefficient (`.add k' _ p, k => gcdCoeffs p (gcd
/// k' k)`).
#[lean_obj::lean_export("Int.Internal.Linear.Poly.gcdCoeffs", boxed)]
pub fn gcd_coeffs(p: &Poly, k: Int) -> Int {
    split(p).0.iter().fold(k, |acc, m| gcd(&m.k, &acc))
}

/// `Poly.isUnsatDvd k p`: `p.getConst % p.gcdCoeffs k != 0` (`%` Euclidean).
#[lean_obj::lean_export("Int.Internal.Linear.Poly.isUnsatDvd", boxed)]
pub fn is_unsat_dvd(k: Int, p: &Poly) -> bool {
    !is_zero(&get_const(p).emod(&gcd_coeffs(p, k)))
}

/// `Poly.leadCoeff p`: `.add a _ _ => a`, else `1`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.leadCoeff", boxed)]
pub fn lead_coeff(p: &Poly) -> Int {
    match p.view() {
        PolyView::Add { k, .. } => k.clone(),
        PolyView::Num { .. } => int(1),
        PolyView::_Phantom(n, _) => match n {},
    }
}

/// `Poly.coeff p x`: the coefficient of the first monomial of `x`, `0` if none.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.coeff", boxed)]
pub fn coeff(p: &Poly, x: &Nat) -> Int {
    let mut p = p;
    loop {
        match p.view() {
            PolyView::Add { k, v, p: rest } => {
                if x == v {
                    return k.clone();
                }
                p = rest;
            }
            PolyView::Num { .. } => return int(0),
            PolyView::_Phantom(n, _) => match n {},
        }
    }
}

/// `Poly.tail p`: `.add _ _ p => p`, else `p`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.tail", boxed)]
pub fn tail(p: &Poly) -> Poly {
    match p.view() {
        PolyView::Add { p: rest, .. } => rest.clone(),
        PolyView::Num { .. } => p.clone(),
        PolyView::_Phantom(n, _) => match n {},
    }
}

#[cfg(test)]
mod tests {
    use lean_types::init::data::int::linear::ExprApi;

    use super::*;
    use crate::arith::num::nat;

    /// `[(k, v), ...] + c`.
    fn poly(ms: &[(i64, u64)], c: i64) -> Poly {
        ms.iter()
            .rev()
            .fold(Poly::num(int(c)), |p, &(k, v)| Poly::add(int(k), nat(v), p))
    }

    fn show(p: &Poly) -> (Vec<(i64, u64)>, i64) {
        let (ms, c) = split(p);
        let ms = ms
            .iter()
            .map(|m| (m.k.to_i64().expect("small"), m.v.to_u64().expect("small")))
            .collect();
        (ms, c.to_i64().expect("small"))
    }

    /// spec 002 FR29: insertion keeps the monomials by decreasing variable, merges equal
    /// variables and drops a monomial that cancels; normalization and combination follow.
    #[test]
    fn polynomials_stay_normalized() {
        let p = poly(&[(2, 5), (3, 2)], 7);
        assert_eq!(
            show(&insert(int(4), nat(9), p.clone())),
            (vec![(4, 9), (2, 5), (3, 2)], 7)
        );
        assert_eq!(
            show(&insert(int(4), nat(3), p.clone())),
            (vec![(2, 5), (4, 3), (3, 2)], 7)
        );
        assert_eq!(
            show(&insert(int(4), nat(5), p.clone())),
            (vec![(6, 5), (3, 2)], 7)
        );
        assert_eq!(show(&insert(int(-2), nat(5), p.clone())), (vec![(3, 2)], 7));
        assert_eq!(
            show(&insert(int(1), nat(0), p.clone())),
            (vec![(2, 5), (3, 2), (1, 0)], 7)
        );
        let messy = poly(&[(1, 2), (5, 7), (-1, 2), (2, 7)], -3);
        assert_eq!(show(&poly_norm(messy)), (vec![(7, 7)], -3));
        let a = poly(&[(2, 5), (3, 2)], 7);
        let b = poly(&[(1, 6), (-3, 2), (4, 1)], -2);
        assert_eq!(show(&combine(a, b)), (vec![(1, 6), (2, 5), (4, 1)], 5));
        assert_eq!(
            show(&combine_prime(1, poly(&[(1, 3)], 1), poly(&[(1, 3)], 2))),
            (vec![(2, 3)], 3)
        );
        assert_eq!(
            show(&combine_prime(0, poly(&[(1, 3)], 1), poly(&[(1, 3)], 2))),
            (vec![(1, 3), (1, 3)], 3)
        );
        assert_eq!(
            show(&add_const(poly(&[(1, 3)], 1), &int(4))),
            (vec![(1, 3)], 5)
        );
        assert_eq!(
            show(&mul(poly(&[(1, 3)], 2), &int(-3))),
            (vec![(-3, 3)], -6)
        );
        assert_eq!(show(&mul(poly(&[(1, 3)], 2), &int(0))), (vec![], 0));
        assert_eq!(
            show(&div(&int(2), poly(&[(4, 3), (-6, 1)], 3))),
            (vec![(2, 3), (-3, 1)], 2)
        );
        assert_eq!(
            show(&tail(&poly(&[(4, 3), (-6, 1)], 3))),
            (vec![(-6, 1)], 3)
        );
        assert_eq!(show(&tail(&poly(&[], 3))), (vec![], 3));
    }

    /// spec 002 FR29: the predicates and queries read the polynomial as Lean's definitions do.
    #[test]
    fn polynomial_queries_follow_their_definitions() {
        assert!(is_unsat_eq(&poly(&[], 3)) && !is_unsat_eq(&poly(&[], 0)));
        assert!(!is_unsat_eq(&poly(&[(1, 1)], 3)));
        assert!(is_valid_eq(&poly(&[], 0)) && !is_valid_eq(&poly(&[(1, 1)], 0)));
        assert!(is_unsat_le(&poly(&[], 1)) && !is_unsat_le(&poly(&[], 0)));
        assert!(
            is_valid_le(&poly(&[], 0))
                && is_valid_le(&poly(&[], -4))
                && !is_valid_le(&poly(&[], 2))
        );
        assert!(is_unsat_diseq(&poly(&[], 0)) && !is_unsat_diseq(&poly(&[], 1)));
        let p = poly(&[(6, 4), (-9, 2)], 4);
        assert_eq!(gcd_coeffs(&p, int(0)).to_i64(), Some(3));
        assert_eq!(gcd_coeffs(&p, int(4)).to_i64(), Some(1));
        assert!(is_unsat_dvd(int(0), &p));
        assert!(!is_unsat_dvd(int(0), &poly(&[(6, 4), (-9, 2)], 3)));
        assert_eq!(get_const(&p).to_i64(), Some(4));
        assert_eq!(lead_coeff(&p).to_i64(), Some(6));
        assert_eq!(lead_coeff(&poly(&[], 5)).to_i64(), Some(1));
        assert_eq!(coeff(&p, &nat(2)).to_i64(), Some(-9));
        assert_eq!(coeff(&p, &nat(3)).to_i64(), Some(0));
        for a in -9i64..=9 {
            for b in [-4i64, -3, -1, 1, 2, 5] {
                let c = -((-a).div_euclid(b));
                assert_eq!(cdiv(&int(a), &int(b)).to_i64(), Some(c), "cdiv {a} {b}");
                let r = -((-a).rem_euclid(b));
                assert_eq!(cmod(&int(a), &int(b)).to_i64(), Some(r), "cmod {a} {b}");
            }
        }
        // `Int.bmod` keeps `3 ↦ -1`, `2 ↦ -2`, `7 ↦ -1` modulo 4 and drops the monomial of `4`.
        assert_eq!(
            show(&bmod_coeffs(nat(4), poly(&[(3, 5), (2, 3), (4, 1)], 7))),
            (vec![(-1, 5), (-2, 3)], -1)
        );
        assert_eq!(show(&bmod_coeffs(nat(1), poly(&[(3, 5)], 7))), (vec![], 0));
    }

    /// spec 002 FR29: `Expr.norm` collects an expression's monomials with their signs and
    /// factors, then normalizes.
    #[test]
    fn expressions_normalize_to_polynomials() {
        let x = |i: u64| Expr::var(nat(i));
        let n = |k: i64| Expr::num(int(k));
        // 3 * (x1 - 2) - (x2 + x1 * 2) + -x3 + 0 * x4 = x1 - x2 - x3 - 6
        let e = Expr::add(
            Expr::add(
                Expr::sub(
                    Expr::mul_l(int(3), Expr::sub(x(1), n(2))),
                    Expr::add(x(2), Expr::mul_r(x(1), int(2))),
                ),
                Expr::neg(x(3)),
            ),
            Expr::mul_l(int(0), x(4)),
        );
        assert_eq!(show(&expr_norm(&e)), (vec![(-1, 3), (-1, 2), (1, 1)], -6));
        assert_eq!(
            show(&to_poly_prime(&Expr::add(x(1), x(2)))),
            (vec![(1, 1), (1, 2)], 0)
        );
    }

    /// spec 002 FR29: a long polynomial is built and normalized in a loop, not by deep
    /// recursion.
    #[test]
    fn long_polynomials_need_no_deep_stack() {
        let n = 200_000u64;
        // By decreasing variable, as normalized: each insertion of `Poly.norm` stops at once.
        let ms: Vec<(i64, u64)> = (0..n).rev().map(|v| (1, v)).collect();
        let p = poly(&ms, 0);
        let q = poly_norm(p.clone());
        let (qm, _) = show(&q);
        assert_eq!(qm.len(), n as usize);
        assert_eq!(qm[0], (1, n - 1));
        let r = combine(q.clone(), mul(q, &int(-1)));
        assert_eq!(show(&r), (vec![], 0));
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::nat;
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.Internal.Linear.hugeFuel", module = "Init.Data.Int.Linear")] pub c_l_int_internal_linear_hugefuel "Int.Internal.Linear.hugeFuel" = { nat(100000000) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "linear/derived.rs"]
pub mod derived;
