//! `Init.Data.Int.Linear` (src/Init/Data/Int/Linear.lean, Lean v4.37.0): the linear integer
//! polynomials of `omega`'s and `grind`'s certificates (`Int.Internal.Linear.Poly`: monomials
//! `k * x_v` by decreasing variable, then a constant).
//!
//! The engine has a polynomial's terms in one block ([`slean_base::linear`], spec 027 FR81): [`block`] and [`lean_poly`] are the ways there
//! and back. Lean's functions on the chains have no port, but for the two that are new in Lean v4.37 ([`cmod`], [`bmod_coeffs`]): a program that
//! calls another one runs Lean's own code.

use lean_obj::{Int, Nat};
use lean_types::init::data::int::linear::{Expr, ExprView, Poly, PolyView};
use lean_types::prelude::*;
use slean_base::linear::{Node, Poly as Block};
use slean_base::number::{Integer, Natural};

/// The terms of `p` in one block, and its number.
pub fn block(mut p: &Poly) -> Block {
    let mut terms = Vec::new();
    loop {
        match p.view() {
            PolyView::Num { k } => return Block::new(terms, Integer::from(k)),
            PolyView::Add { k, v, p: rest } => {
                terms.push((Integer::from(k), Natural::from(v)));
                p = rest;
            }
            PolyView::_Phantom(n, _) => match n {},
        }
    }
}

/// `p` as Lean has it.
pub fn lean_poly(p: &Block) -> Poly {
    let end = Poly::num(Int::from(p.constant()));
    let terms = p.terms().iter().rev();
    terms.fold(end, |p, (k, v)| Poly::add(Int::from(k), Nat::from(v), p))
}

/// `Expr.norm e` in one block.
pub fn normalized(e: &Expr) -> Block {
    let p = Block::of(e, |e| match e.view() {
        ExprView::Num { v } => Node::Num(Integer::from(v)),
        ExprView::Var { i } => Node::Var(Natural::from(i)),
        ExprView::Add { a, b } => Node::Add(a, b),
        ExprView::Sub { a, b } => Node::Sub(a, b),
        ExprView::MulL { k, a } | ExprView::MulR { a, k } => Node::Mul(Integer::from(k), a),
        ExprView::Neg { a } => Node::Neg(a),
    });
    p.norm()
}

/// `(a.sub b).norm` in one block.
pub fn difference(a: &Expr, b: &Expr) -> Block {
    normalized(&Expr::sub(a.clone(), b.clone()))
}

/// `cdiv a b`: `-((-a) / b)`, the ceiling of `a / b` (`/` Euclidean).
pub fn cdiv(a: &Int, b: &Int) -> Int {
    a.neg().ediv(b).neg()
}

/// `cmod a b`: `-((-a) % b)`, the remainder matching [`cdiv`] (`%` Euclidean).
#[lean_obj::lean_export("Int.Internal.Linear.cmod", boxed)]
pub fn cmod(a: &Int, b: &Int) -> Int {
    a.neg().emod(b).neg()
}

/// `Poly.bmodCoeffs m p`: every coefficient and the constant modulo `m`, each the one nearest to 0 (`Int.bmod`), without the monomials whose
/// coefficient is 0 then.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.bmodCoeffs")]
pub fn bmod_coeffs(m: Nat, p: Poly) -> Poly {
    lean_poly(&block(&p).bmod_coeffs(&Natural::from(&m)))
}

#[cfg(test)]
mod tests {
    use lean_types::init::data::int::linear::ExprApi;

    use super::*;
    use crate::arith::num::{int, nat};

    /// spec 002 FR29: a chain and its block say the same, also with terms in no order, a variable twice, a coefficient of 0 and numbers past
    /// a word.
    #[test]
    fn a_chain_comes_back_from_its_block() {
        let far = int(i64::MAX).mul(&int(i64::MAX));
        let terms = [(int(3), 1), (int(0), 7), (far.clone(), 1), (int(-5), 0)];
        for n in 0..=terms.len() {
            let end = Poly::num(far.neg());
            let add = |p, (k, v): &(Int, u64)| Poly::add(k.clone(), nat(*v), p);
            let p = terms[..n].iter().rfold(end, add);
            let b = block(&p);
            assert_eq!(
                (b.terms().len(), b.constant()),
                (n, &Integer::from(&far.neg()))
            );
            let same = |((k, v), (k2, v2)): (&(Integer, Natural), &(Int, u64))| {
                *k == Integer::from(k2) && *v == Natural::from(*v2)
            };
            assert!(b.terms().iter().zip(&terms).all(same));
            assert!(block(&lean_poly(&b)) == b);
        }
    }

    /// spec 002 FR29: `Expr.norm` collects an expression's monomials with their signs and
    /// factors, then normalizes.
    #[test]
    fn expressions_normalize_to_polynomials() {
        let x = |i: u64| Expr::var(nat(i));
        let n = |k: i64| Expr::num(int(k));
        // 3 * (x1 - 2) - (x2 + x1 * 2) + -x3 + 0 * x4 = x1 - x2 - x3 - 6
        let (a, b) = (
            Expr::mul_l(int(3), Expr::sub(x(1), n(2))),
            Expr::add(x(2), Expr::mul_r(x(1), int(2))),
        );
        let e = Expr::add(
            Expr::add(Expr::sub(a.clone(), b.clone()), Expr::neg(x(3))),
            Expr::mul_l(int(0), x(4)),
        );
        let poly = |terms: &[(i64, u64)]| {
            let term = |(k, v): &(i64, u64)| (Integer::from(*k), Natural::from(*v));
            Block::new(terms.iter().map(term).collect(), Integer::from(-6i64))
        };
        assert!(normalized(&e) == poly(&[(-1, 3), (-1, 2), (1, 1)]));
        assert!(difference(&a, &b) == poly(&[(-1, 2), (1, 1)]));
    }

    /// spec 002 FR29: the ceiling of a quotient, and what's left then, for divisors of both signs.
    #[test]
    fn a_quotient_is_rounded_up() {
        for a in -9i64..=9 {
            for b in [-4i64, -3, -1, 1, 2, 5] {
                let c = -((-a).div_euclid(b));
                assert_eq!(cdiv(&int(a), &int(b)).to_i64(), Some(c), "cdiv {a} {b}");
                let r = -((-a).rem_euclid(b));
                assert_eq!(cmod(&int(a), &int(b)).to_i64(), Some(r), "cmod {a} {b}");
            }
        }
    }

    /// spec 002 FR29: `Int.bmod` makes -1 of 3, -2 of 2 and -1 of 7 modulo 4, and the monomial of 4 goes.
    #[test]
    fn coefficients_are_the_ones_nearest_to_0() {
        let poly = |terms: &[(i64, u64)], c: i64| {
            let add = |p, (k, v): &(i64, u64)| Poly::add(int(*k), nat(*v), p);
            terms.iter().rfold(Poly::num(int(c)), add)
        };
        let same = |a: &Poly, b: &Poly| block(a) == block(b);
        let p = bmod_coeffs(nat(4), poly(&[(3, 5), (2, 3), (4, 1)], 7));
        assert!(same(&p, &poly(&[(-1, 5), (-2, 3)], -1)));
        assert!(same(
            &bmod_coeffs(nat(1), poly(&[(3, 5)], 7)),
            &poly(&[], 0)
        ));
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
