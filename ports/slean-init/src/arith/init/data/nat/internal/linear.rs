//! `Init.Data.Nat.Internal.Linear` (src/Init/Data/Nat/Internal/Linear.lean, Lean v4.36.0): the
//! linear natural-number polynomials of `Nat.Linear`'s `simp` arithmetic normalization
//! (`Poly := List (Nat × Var)`, monomials `(k, v)` by increasing variable, numerals on the
//! variable `fixedVar`) and their constraints.
//!
//! Lean's list functions recurse along the list; the ports loop and build the same lists.

use crate::arith::num::nat;
use lean_obj::Nat;
use lean_types::containers::ListView;
use lean_types::init::data::nat::internal::linear::{
    Expr, ExprApi, ExprCnstr, ExprCnstrApi, ExprView, PolyCnstr, PolyCnstrApi,
};
use lean_types::prelude::*;
use lean_types::{List, Prod};

/// `Poly`: a list of `(coefficient, variable)` pairs.
type Poly = List<Prod<Nat, Nat>>;

/// `fixedVar`: the variable of numerals (its denotation is always 1).
const FIXED_VAR: u64 = 100_000_000;

fn fixed_var() -> Nat {
    nat(FIXED_VAR)
}

/// The pairs of a polynomial, in order.
fn pairs(p: &Poly) -> Vec<(Nat, Nat)> {
    p.iter()
        .map(|kv| (kv.fst().clone(), kv.snd().clone()))
        .collect()
}

/// `(k, v) :: tail` for the pairs `ms` in order.
fn prepend(ms: Vec<(Nat, Nat)>, tail: Poly) -> Poly {
    ms.into_iter()
        .rev()
        .fold(tail, |p, (k, v)| List::cons(Prod::new(k, v), p))
}

/// `Expr.toPoly.go coeff e r`: `e`'s monomials, times `coeff`, in front of `r` (`go coeff a ∘ go
/// coeff b` for a sum: `b`'s first, then `a`'s in front).
fn to_poly_go(coeff: &Nat, e: &Expr, r: Poly) -> Poly {
    match e.view() {
        ExprView::Num { v: k } => {
            if k.is_zero() {
                r
            } else {
                List::cons(Prod::new(coeff.mul(k), fixed_var()), r)
            }
        }
        ExprView::Var { i } => List::cons(Prod::new(coeff.clone(), i.clone()), r),
        ExprView::Add { a, b } => {
            let r = to_poly_go(coeff, b, r);
            to_poly_go(coeff, a, r)
        }
        ExprView::MulL { k, a } | ExprView::MulR { a, k } => {
            if k.is_zero() {
                r
            } else {
                to_poly_go(&coeff.mul(k), a, r)
            }
        }
        ExprView::_Phantom(n, _) => match n {},
    }
}

/// `Expr.toPoly e`: `go 1 e []`.
#[lean_obj::lean_export("Nat.Internal.Linear.Expr.toPoly", boxed)]
pub fn expr_to_poly(e: &Expr) -> Poly {
    to_poly_go(&nat(1), e, List::nil())
}

/// `Expr.inc e`: `.add e (.num 1)`.
#[lean_obj::lean_export("Nat.Internal.Linear.Expr.inc")]
pub fn inc(e: Expr) -> Expr {
    Expr::add(e, Expr::num(nat(1)))
}

/// `Poly.insert k v p`: `(k, v)` before the first monomial with a larger variable, or added to
/// the coefficient of `v`.
fn insert(k: Nat, v: Nat, p: &Poly) -> Poly {
    let mut front = Vec::new();
    let mut p = p.clone();
    loop {
        let next = match p.view() {
            ListView::Nil => return prepend(front, List::cons(Prod::new(k, v), List::nil())),
            ListView::Cons { head, tail } => {
                let (k2, v2) = (head.fst(), head.snd());
                if v < *v2 {
                    return prepend(front, List::cons(Prod::new(k, v), p.clone()));
                }
                if v == *v2 {
                    let merged = Prod::new(k.add(k2), v2.clone());
                    return prepend(front, List::cons(merged, tail.clone()));
                }
                front.push((k2.clone(), v2.clone()));
                tail.clone()
            }
        };
        p = next;
    }
}

/// `Poly.norm p`: `go p []`, inserting the monomials from the first to the last.
#[lean_obj::lean_export("Nat.Internal.Linear.Poly.norm")]
pub fn poly_norm(p: Poly) -> Poly {
    pairs(&p)
        .into_iter()
        .fold(List::nil(), |r, (k, v)| insert(k, v, &r))
}

/// `r.reverse ++ m` for the pairs `r` in the order they were consed onto `r` (the head last).
fn reverse_append(r: Vec<(Nat, Nat)>, m: Poly) -> Poly {
    prepend(r, m)
}

/// `hugeFuel` of Nat/Internal/Linear.lean.
pub(crate) const HUGE_FUEL: u64 = 1_000_000;

/// `Poly.cancelAux fuel m₁ m₂ r₁ r₂`: the monomials of two normalized polynomials with each
/// variable's smaller coefficient subtracted from both sides; when the fuel runs out, the rest
/// appended. `r₁` and `r₂` are the pairs consed so far, the latest last.
fn cancel_aux(fuel: u64, m1: Poly, m2: Poly) -> (Poly, Poly) {
    let (mut m1, mut m2) = (m1, m2);
    let (mut r1, mut r2): (Vec<(Nat, Nat)>, Vec<(Nat, Nat)>) = (Vec::new(), Vec::new());
    let mut fuel = fuel;
    loop {
        if fuel == 0 {
            return (reverse_append(r1, m1), reverse_append(r2, m2));
        }
        fuel -= 1;
        let (n1, n2) = match (m1.view(), m2.view()) {
            // `| m₁, [] => (r₁.reverse ++ m₁, r₂.reverse)`.
            (_, ListView::Nil) => {
                return (
                    reverse_append(r1, m1.clone()),
                    reverse_append(r2, List::nil()),
                );
            }
            // `| [], m₂ => (r₁.reverse, r₂.reverse ++ m₂)`.
            (ListView::Nil, _) => {
                return (
                    reverse_append(r1, List::nil()),
                    reverse_append(r2, m2.clone()),
                );
            }
            (ListView::Cons { head: h1, tail: t1 }, ListView::Cons { head: h2, tail: t2 }) => {
                let (k1, v1) = (h1.fst(), h1.snd());
                let (k2, v2) = (h2.fst(), h2.snd());
                if v1 < v2 {
                    r1.push((k1.clone(), v1.clone()));
                    (t1.clone(), m2.clone())
                } else if v2 < v1 {
                    r2.push((k2.clone(), v2.clone()));
                    (m1.clone(), t2.clone())
                } else if k1 < k2 {
                    r2.push((k2.sub(k1), v1.clone()));
                    (t1.clone(), t2.clone())
                } else if k2 < k1 {
                    r1.push((k1.sub(k2), v1.clone()));
                    (t1.clone(), t2.clone())
                } else {
                    (t1.clone(), t2.clone())
                }
            }
        };
        m1 = n1;
        m2 = n2;
    }
}

/// `Poly.cancel p₁ p₂`: `cancelAux hugeFuel p₁ p₂ [] []`.
fn cancel(p1: Poly, p2: Poly) -> (Poly, Poly) {
    cancel_aux(HUGE_FUEL, p1, p2)
}

/// `Poly.isZero p`: `p = []`.
fn is_zero(p: &Poly) -> bool {
    p.is_nil()
}

/// `Poly.isNonZero p`: whether the numeral monomial has a positive coefficient (the first
/// monomial on `fixedVar`).
fn is_non_zero(p: &Poly) -> bool {
    let fixed = fixed_var();
    for kv in p.iter() {
        if *kv.snd() == fixed {
            return !kv.fst().is_zero();
        }
    }
    false
}

/// `ExprCnstr.toPoly c`: `{ c with lhs := c.lhs.toPoly, rhs := c.rhs.toPoly }`.
#[lean_obj::lean_export("Nat.Internal.Linear.ExprCnstr.toPoly")]
pub fn expr_cnstr_to_poly(c: ExprCnstr) -> PolyCnstr {
    PolyCnstr::mk(c.eq(), expr_to_poly(c.lhs()), expr_to_poly(c.rhs()))
}

/// `PolyCnstr.norm c`: both sides normalized, then cancelled.
#[lean_obj::lean_export("Nat.Internal.Linear.PolyCnstr.norm")]
pub fn poly_cnstr_norm(c: PolyCnstr) -> PolyCnstr {
    let (lhs, rhs) = cancel(poly_norm(c.lhs().clone()), poly_norm(c.rhs().clone()));
    PolyCnstr::mk(c.eq(), lhs, rhs)
}

/// `PolyCnstr.isUnsat c`: for `=`, one side zero and the other nonzero; for `≤`, the left side
/// nonzero and the right side zero.
#[lean_obj::lean_export("Nat.Internal.Linear.PolyCnstr.isUnsat", boxed)]
pub fn is_unsat(c: &PolyCnstr) -> bool {
    if c.eq() {
        (is_zero(c.lhs()) && is_non_zero(c.rhs())) || (is_non_zero(c.lhs()) && is_zero(c.rhs()))
    } else {
        is_non_zero(c.lhs()) && is_zero(c.rhs())
    }
}

/// `PolyCnstr.isValid c`: for `=`, both sides zero; for `≤`, the left side zero.
#[lean_obj::lean_export("Nat.Internal.Linear.PolyCnstr.isValid", boxed)]
pub fn is_valid(c: &PolyCnstr) -> bool {
    if c.eq() {
        is_zero(c.lhs()) && is_zero(c.rhs())
    } else {
        is_zero(c.lhs())
    }
}

/// `monomialToExpr k v`: `.num k` on `fixedVar`, `.var v` for `k = 1`, else `.mulL k (.var v)`.
fn monomial_to_expr(k: &Nat, v: &Nat) -> Expr {
    if *v == fixed_var() {
        Expr::num(k.clone())
    } else if *k == nat(1) {
        Expr::var(v.clone())
    } else {
        Expr::mul_l(k.clone(), Expr::var(v.clone()))
    }
}

/// `Poly.toExpr p`: `.num 0` for `[]`, else the monomials summed from the left.
#[lean_obj::lean_export("Nat.Internal.Linear.Poly.toExpr")]
pub fn poly_to_expr(p: List<Prod<Nat, Nat>>) -> Expr {
    let mut it = p.iter();
    let Some(first) = it.next() else {
        return Expr::num(nat(0));
    };
    it.fold(monomial_to_expr(first.fst(), first.snd()), |e, kv| {
        Expr::add(e, monomial_to_expr(kv.fst(), kv.snd()))
    })
}

/// `PolyCnstr.toExpr c`: `{ c with lhs := c.lhs.toExpr, rhs := c.rhs.toExpr }`.
#[lean_obj::lean_export("Nat.Internal.Linear.PolyCnstr.toExpr")]
pub fn poly_cnstr_to_expr(c: PolyCnstr) -> ExprCnstr {
    ExprCnstr::mk(
        c.eq(),
        poly_to_expr(c.lhs().clone()),
        poly_to_expr(c.rhs().clone()),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn poly(ms: &[(u64, u64)]) -> Poly {
        prepend(
            ms.iter().map(|&(k, v)| (nat(k), nat(v))).collect(),
            List::nil(),
        )
    }

    fn show(p: &Poly) -> Vec<(u64, u64)> {
        pairs(p)
            .iter()
            .map(|(k, v)| (k.to_u64().expect("small"), v.to_u64().expect("small")))
            .collect()
    }

    const F: u64 = FIXED_VAR;

    /// spec 002 FR29: `Expr.toPoly`, normalization and cancellation give Lean's lists.
    #[test]
    fn natural_polynomials_normalize_and_cancel() {
        let x = |i: u64| Expr::var(nat(i));
        // 2 * (x3 + 4) + x1 * 0 + x1 + 0 = [(2, 3), (8, F), (1, 1)]
        let e = Expr::add(
            Expr::add(
                Expr::add(
                    Expr::mul_l(nat(2), Expr::add(x(3), Expr::num(nat(4)))),
                    Expr::mul_r(x(1), nat(0)),
                ),
                x(1),
            ),
            Expr::num(nat(0)),
        );
        assert_eq!(show(&expr_to_poly(&e)), vec![(2, 3), (8, F), (1, 1)]);
        assert_eq!(
            show(&poly_norm(expr_to_poly(&e))),
            vec![(1, 1), (2, 3), (8, F)]
        );
        assert_eq!(
            show(&poly_norm(poly(&[(1, 2), (3, 1), (4, 2)]))),
            vec![(3, 1), (5, 2)]
        );
        let (l, r) = cancel(
            poly(&[(3, 1), (2, 2), (5, F)]),
            poly(&[(1, 1), (2, 2), (7, 4), (9, F)]),
        );
        assert_eq!((show(&l), show(&r)), (vec![(2, 1)], vec![(7, 4), (4, F)]));
        let (l, r) = cancel(poly(&[(1, 5), (2, 6)]), poly(&[]));
        assert_eq!((show(&l), show(&r)), (vec![(1, 5), (2, 6)], vec![]));
        let (l, r) = cancel(poly(&[(1, 1)]), poly(&[(1, 2), (3, 3)]));
        assert_eq!((show(&l), show(&r)), (vec![(1, 1)], vec![(1, 2), (3, 3)]));
        let (l, r) = cancel_aux(1, poly(&[(2, 1), (1, 5)]), poly(&[(1, 1), (4, 6)]));
        assert_eq!((show(&l), show(&r)), (vec![(1, 1), (1, 5)], vec![(4, 6)]));
    }

    /// spec 002 FR29: constraints normalize both sides and decide trivial truth and falsity as
    /// Lean's definitions do; polynomials print back to expressions from the left.
    #[test]
    fn natural_constraints_follow_their_definitions() {
        let c = |eq: bool, l: &[(u64, u64)], r: &[(u64, u64)]| PolyCnstr::mk(eq, poly(l), poly(r));
        assert!(is_unsat(&c(true, &[], &[(3, F)])));
        assert!(is_unsat(&c(true, &[(3, F)], &[])));
        assert!(!is_unsat(&c(true, &[(3, 2)], &[])));
        assert!(is_unsat(&c(false, &[(1, 2), (3, F)], &[])));
        assert!(!is_unsat(&c(false, &[], &[(3, F)])));
        assert!(is_valid(&c(true, &[], &[])) && !is_valid(&c(true, &[], &[(1, F)])));
        assert!(is_valid(&c(false, &[], &[(1, 1)])) && !is_valid(&c(false, &[(1, 1)], &[])));
        let n = poly_cnstr_norm(c(false, &[(2, 1), (1, 1), (4, F)], &[(3, 1), (6, F)]));
        assert!(!n.eq());
        assert_eq!((show(n.lhs()), show(n.rhs())), (vec![], vec![(2, F)]));
        let e = poly_to_expr(poly(&[(1, 2), (3, 4), (5, F)]));
        let ec = poly_cnstr_to_expr(c(true, &[(1, 2), (3, 4), (5, F)], &[]));
        assert!(ec.eq());
        let back = expr_cnstr_to_poly(ec);
        assert_eq!(show(back.lhs()), show(&expr_to_poly(&e)));
        assert_eq!(show(back.lhs()), vec![(1, 2), (3, 4), (5, F)]);
        assert_eq!(show(back.rhs()), vec![]);
        assert_eq!(
            show(&expr_to_poly(&inc(Expr::var(nat(7))))),
            vec![(1, 7), (1, F)]
        );
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::nat;
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.Internal.Linear.fixedVar", module = "Init.Data.Nat.Internal.Linear")] pub c_l_nat_internal_linear_fixedvar "Nat.Internal.Linear.fixedVar" = { nat(100000000) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.Internal.Linear.hugeFuel", module = "Init.Data.Nat.Internal.Linear")] pub c_l_nat_internal_linear_hugefuel "Nat.Internal.Linear.hugeFuel" = { nat(1000000) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "linear/derived.rs"]
pub mod derived;
