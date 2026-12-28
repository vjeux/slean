//! Port of Lean v4.35.0's `src/Init/Grind/Ring/CommSolver.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0), of what slean asks:
//! the commutative ring solver's monomials and polynomials, which its own code has in blocks ([`slean_base::ring`], spec 027 FR82), as Lean's
//! chains and back, and the conversion of ring expressions into them.
//!
//! **None of Lean's functions on the chains has an export:** a program that calls one runs Lean's own code. To make blocks of a chain for each call,
//! and a chain of the result, takes the square of the time where a program goes along one, and shares nothing of what it was given.

use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{
    Expr, ExprView, Mon, MonApi as _, MonView, Poly, PolyApi as _, PolyView, Power, PowerApi as _,
};
use slean_base::heartbeats::{as_int, in_place, int, nat_abs};
use slean_base::number::{Integer, Natural};
use slean_base::ring::{BOTH_NEW, Modulo, Mon as Monomial, Poly as Polynomial, Term, is_multiple};
use slean_leanobj::abi::OffTheCount;

/// The powers of `m` in one block.
pub fn powers_of(mut m: &Mon) -> Monomial {
    let mut powers = Vec::new();
    while let MonView::Mult { p, m: rest } = m.view() {
        powers.push((Natural::from(p.x()), Natural::from(p.k())));
        m = rest;
    }
    Monomial::new(powers)
}

/// `m` as Lean has it. (Its cells have counted where they were made: spec 001 FR5.)
pub fn lean_mon(m: &Monomial) -> Mon {
    let _off = OffTheCount::from_here();
    let power = |(x, k): &(Natural, Natural)| Power::mk(Nat::from(x), Nat::from(k));
    let powers = m.powers();
    let before = |m, p| Mon::mult(power(p), m);
    powers.iter().rev().fold(Mon::unit(), before)
}

/// The terms of `p` in one block, and its constant.
pub fn terms_of(mut p: &Poly) -> Polynomial {
    let mut terms = Vec::new();
    loop {
        match p.view() {
            PolyView::Num { k } => return Polynomial::new(terms, k.into()),
            PolyView::Add { k, v, p: rest } => {
                terms.push((k.into(), powers_of(v)));
                p = rest;
            }
        }
    }
}

/// `n`, an [`Integer`] or a [`Natural`], as Lean has it. (It has counted where it was made: spec 001 FR5.)
pub fn number<N: lean_obj::Value>(n: impl Into<N>) -> N {
    let _off = OffTheCount::from_here();
    n.into()
}

/// `p` as Lean has it. (Its cells and its numbers have counted where they were made.)
pub fn lean_poly(p: &Polynomial) -> Poly {
    let _off = OffTheCount::from_here();
    let terms = p.terms().iter().rev();
    let terms: Vec<(Int, Mon)> = terms.map(|(k, m)| (k.into(), lean_mon(m))).collect();
    let last = Poly::num(p.constant().into());
    terms.into_iter().fold(last, |p, (k, m)| Poly::add(k, m, p))
}

/// `n ^ k`
pub fn power_of_int(n: &Integer, k: &Nat) -> Integer {
    Integer::from(&crate::arith::num::int_pow(&number(n), k))
}

fn zero() -> Polynomial {
    Polynomial::num(Integer::ZERO)
}

/// No characteristic.
const NONE: Modulo<'static> = Modulo(None);

/// How `Expr.toPoly` and its variants differ.
#[derive(Clone, Copy)]
struct Reading<'a> {
    commutative: bool,
    modulo: Modulo<'a>,
    /// `toPolyS_nc`: an integer is its absolute value, and what a semiring lacks is 0.
    semiring: bool,
}

impl Reading<'_> {
    fn number(self, k: Integer) -> Integer {
        if self.semiring {
            as_int(nat_abs(&k)).clone().into()
        } else {
            self.modulo.of(k)
        }
    }

    fn poly(self, e: &Expr) -> Polynomial {
        let (go, modulo) = (|e: &Expr| self.poly(e), self.modulo);
        let negated = |p: Polynomial| in_place(|| p.mul_const(&Integer::from(-1), modulo));
        let sum = |a: Polynomial, b: Polynomial| a.combine(&b, modulo, BOTH_NEW);
        match e.view() {
            ExprView::Neg { .. } | ExprView::Sub { .. } | ExprView::IntCast { .. }
                if self.semiring =>
            {
                zero()
            }
            ExprView::Num { k } | ExprView::IntCast { k } => {
                Polynomial::new_num(self.number(k.into()))
            }
            ExprView::NatCast { k } => {
                Polynomial::new_num(self.number(as_int(&k.into()).clone().into()))
            }
            ExprView::Var { i } => Polynomial::power(i.into(), Natural::ONE),
            ExprView::Add { a, b } => sum(go(a), go(b)),
            ExprView::Mul { a, b } => go(a).mul_onto(&go(b), self.commutative, modulo, zero()),
            ExprView::Neg { a } => negated(go(a)),
            ExprView::Sub { a, b } => sum(go(a), negated(go(b))),
            // (`toPolyS_nc` has no case for the exponent 0, and a variable is the only base for which that shows: `x ^ 0` stays a monomial)
            ExprView::Pow { a, k }
                if k.is_zero() && !(self.semiring && matches!(a.view(), ExprView::Var { .. })) =>
            {
                Polynomial::num(Integer::ONE)
            }
            ExprView::Pow { a, k } => match a.view() {
                ExprView::Num { k: n } => Polynomial::new_num(self.power(n.into(), k)),
                // (`toPolyC` and `toPolyS_nc` have no such case: `powC` gives the same there, but for its many steps)
                ExprView::IntCast { k: n } if self.is_plain() => {
                    Polynomial::new_num(self.power(n.into(), k))
                }
                ExprView::NatCast { k: n } if self.is_plain() => {
                    Polynomial::new_num(self.power(as_int(&n.into()).clone().into(), k))
                }
                ExprView::Var { i } => Polynomial::power(i.into(), k.into()),
                _ => go(a).pow(k.cut(), self.commutative, modulo),
            },
        }
    }

    fn is_plain(self) -> bool {
        self.modulo.0.is_none() && !self.semiring
    }

    /// `n ^ k`
    fn power(self, n: Integer, k: &Nat) -> Integer {
        self.number(power_of_int(&n, k))
    }
}

/// `Expr.toPoly e`, `toPolyC e c` and the like.
pub fn poly_of(e: &Expr, commutative: bool, modulo: Modulo<'_>) -> Polynomial {
    let semiring = false;
    let reading = Reading {
        commutative,
        modulo,
        semiring,
    };
    reading.poly(e)
}

/// `Expr.toPolyS_nc e`
pub fn poly_of_semiring_nc(e: &Expr) -> Polynomial {
    let (commutative, modulo, semiring) = (false, NONE, true);
    let reading = Reading {
        commutative,
        modulo,
        semiring,
    };
    reading.poly(e)
}

/// `p.cancelVar c x`
pub fn cancel_var(c: &Integer, x: &Natural, p: &Polynomial) -> Polynomial {
    // `cancelVar'`
    let without = |acc: Polynomial, (k, m): &Term| {
        let n = m.degree_of(x);
        if !n.is_zero() {
            let by = power_of_int(c, &Nat::from(&n));
            if is_multiple(k, &by) {
                let k = int(k.ediv_emod(&by).0);
                return acc.insert_into(&k, &m.cancel_var(x), NONE);
            }
        }
        acc.insert_into(k, m, NONE)
    };
    let acc = p.terms().iter().fold(zero(), without);
    in_place(|| acc.add_const(p.constant(), NONE))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::nat;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.CommRing.hugeFuel", module = "Init.Grind.Ring.CommSolver")] pub c_l_lean_grind_commring_hugefuel "Lean.Grind.CommRing.hugeFuel" = { nat(1000000) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "comm_solver/derived.rs"]
pub mod derived;
