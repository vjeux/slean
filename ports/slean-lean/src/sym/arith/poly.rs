//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/Poly.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0), of what slean asks:
//! a polynomial of the commutative ring solver's, which its own code has in a block ([`slean_base::ring`], spec 027 FR82), as a ring expression.
//! The operations are [`slean_base::ring`]'s; a program that calls Lean's functions on the chains runs Lean's own code.

use lean_obj::Int;
use lean_types::init::grind::ring::comm_solver::{Expr, ExprApi as _};
use slean_base::number::{Integer, Natural};
use slean_base::ring::{Mon as Monomial, Poly as Polynomial, Term};
use slean_init::tactics::init::grind::ring::comm_solver::number;
use slean_leanobj::abi::OffTheCount;

/// `x` or `x ^ k`
fn power_expr((x, k): &(Natural, Natural)) -> Expr {
    // (Lean has both already)
    let x = Expr::var(number(x));
    if *k == Natural::ONE {
        x
    } else {
        Expr::pow(x, number(k))
    }
}

/// `acc` times the powers of `m`, left-nested; `1` where there's neither.
fn times_powers(acc: Option<Expr>, m: &Monomial) -> Expr {
    let powers = m.powers();
    let all = acc.into_iter().chain(powers.iter().map(power_expr));
    // (a closed term of Lean's: it's made once there)
    let one = || {
        let _off = OffTheCount::from_here();
        Expr::num(Int::from_i64(1))
    };
    all.reduce(Expr::mul).unwrap_or_else(one)
}

/// `m` or `k * m`
fn term_expr((k, m): &Term) -> Expr {
    let m = times_powers(None, m);
    if *k == Integer::ONE {
        m
    } else {
        Expr::mul(Expr::num(number(k)), m)
    }
}

/// `acc` plus the terms of `p`, left-nested, the constant last unless it is `0`.
fn plus_terms(acc: Option<Expr>, p: &Polynomial) -> Expr {
    let last = || Expr::num(number(p.constant()));
    let all = acc.into_iter().chain(p.terms().iter().map(term_expr));
    match all.reduce(Expr::add) {
        Some(e) if p.constant().is_zero() => e,
        Some(e) => Expr::add(e, last()),
        None => last(),
    }
}

/// `p.toExpr`
pub fn poly_ring_expr(p: &Polynomial) -> Expr {
    plus_terms(None, p)
}
