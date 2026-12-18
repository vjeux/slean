//! Port of Lean v4.35.0's `src/Lean/Meta/Sym/Arith/Poly.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): monomial and polynomial operations of the commutative ring solver
//! (`Lean.Grind.CommRing`, whose types and core operations are in `Init.Grind.Ring.CommSolver`).
//!
//! On lean-types' handles (SAFETY.md); the entry points
//! below still take raw pointers until IR's `export!`.

use lean_obj::{Int, Nat};
use lean_types::Option as LOption;
use lean_types::init::grind::ring::comm_solver::{Expr, Mon, MonView, Poly, PolyView, Power};
use lean_types::lean::meta::sym::arith::poly::SPolResult;
use lean_types::prelude::*;

use std::cmp::Ordering;

fn nat(n: usize) -> Nat {
    Nat::small(n)
}

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

/// `Mon.sharesVar m₁ m₂`: whether the monomials share a variable.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.sharesVar", boxed)]
pub fn mon_shares_var(mut m1: &Mon, mut m2: &Mon) -> bool {
    loop {
        let (MonView::Mult { p: pw1, m: r1 }, MonView::Mult { p: pw2, m: r2 }) =
            (m1.view(), m2.view())
        else {
            return false;
        };
        match pw1.x().cmp(pw2.x()) {
            Ordering::Equal => return true,
            Ordering::Less => m1 = r1,
            Ordering::Greater => m2 = r2,
        }
    }
}

/// `Mon.lcm m₁ m₂`: the least common multiple.
pub fn mon_lcm(m1: &Mon, m2: &Mon) -> Mon {
    match (m1.view(), m2.view()) {
        (MonView::Unit, _) => m2.clone(),
        (_, MonView::Unit) => m1.clone(),
        (MonView::Mult { p: pw1, m: r1 }, MonView::Mult { p: pw2, m: r2 }) => {
            match pw1.x().cmp(pw2.x()) {
                Ordering::Equal => Mon::mult(
                    Power::mk(pw1.x().clone(), pw1.k().max(pw2.k()).clone()),
                    mon_lcm(r1, r2),
                ),
                Ordering::Less => Mon::mult(pw1.clone(), mon_lcm(r1, m2)),
                Ordering::Greater => Mon::mult(pw2.clone(), mon_lcm(m1, r2)),
            }
        }
    }
}

/// `Mon.divides m₁ m₂`: whether `m₁` divides `m₂`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.divides", boxed)]
pub fn mon_divides(mut m1: &Mon, mut m2: &Mon) -> bool {
    loop {
        match (m1.view(), m2.view()) {
            (MonView::Unit, _) => return true,
            (_, MonView::Unit) => return false,
            (MonView::Mult { p: pw1, m: r1 }, MonView::Mult { p: pw2, m: r2 }) => {
                match pw1.x().cmp(pw2.x()) {
                    Ordering::Equal => {
                        if pw1.k() > pw2.k() {
                            return false;
                        }
                        (m1, m2) = (r1, r2);
                    }
                    Ordering::Less => return false,
                    Ordering::Greater => m2 = r2,
                }
            }
        }
    }
}

/// `Mon.div m₁ m₂`: `m₁ / m₂`, given that `m₂` divides `m₁`.
pub fn mon_div(m1: &Mon, m2: &Mon) -> Mon {
    match (m1.view(), m2.view()) {
        (_, MonView::Unit) => m1.clone(),
        (MonView::Unit, _) => Mon::unit(),
        (MonView::Mult { p: pw1, m: r1 }, MonView::Mult { p: pw2, m: r2 }) => {
            match pw1.x().cmp(pw2.x()) {
                Ordering::Equal => {
                    let k = pw1.k().sub(pw2.k());
                    if k.is_zero() {
                        mon_div(r1, r2)
                    } else {
                        Mon::mult(Power::mk(pw1.x().clone(), k), mon_div(r1, r2))
                    }
                }
                Ordering::Less => Mon::mult(pw1.clone(), mon_div(r1, m2)),
                Ordering::Greater => Mon::unit(),
            }
        }
    }
}

/// `Mon.coprime m₁ m₂`: whether the monomials have no variable in common.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.coprime", boxed)]
pub fn mon_coprime(mut m1: &Mon, mut m2: &Mon) -> bool {
    loop {
        let (MonView::Mult { p: pw1, m: r1 }, MonView::Mult { p: pw2, m: r2 }) =
            (m1.view(), m2.view())
        else {
            return true;
        };
        match pw1.x().cmp(pw2.x()) {
            Ordering::Equal => return false,
            Ordering::Less => m1 = r1,
            Ordering::Greater => m2 = r2,
        }
    }
}

/// `Poly.mulConst' p k char?`.
pub fn poly_mul_const_c(p: Poly, k: &Int, char: &LOption<Nat>) -> Poly {
    match char.get() {
        Some(c) => {
            slean_init::tactics::init::grind::ring::comm_solver::mul_const_c(k, p, c.clone())
        }
        None => slean_init::tactics::init::grind::ring::comm_solver::mul_const(k, p),
    }
}

/// `Poly.mulMon' p k m char?`.
pub fn poly_mul_mon_c(p: Poly, k: &Int, m: Mon, char: &LOption<Nat>) -> Poly {
    match char.get() {
        Some(c) => {
            slean_init::tactics::init::grind::ring::comm_solver::mul_mon_c(k, m, p, c.clone())
        }
        None => slean_init::tactics::init::grind::ring::comm_solver::mul_mon(k, m, p),
    }
}

/// `Poly.combine' p₁ p₂ char?`.
pub fn poly_combine_c(p1: Poly, p2: Poly, char: &LOption<Nat>) -> Poly {
    match char.get() {
        Some(c) => {
            slean_init::tactics::init::grind::ring::comm_solver::combine_c(p1, p2, c.clone())
        }
        None => slean_init::tactics::init::grind::ring::comm_solver::combine(p1, p2),
    }
}

/// `Poly.spol p₁ p₂ char?`: the S-polynomial of `p₁` and `p₂` and the factors applied to them.
pub fn poly_spol(p1: &Poly, p2: &Poly, char: &LOption<Nat>) -> SPolResult {
    let (
        PolyView::Add {
            k: k1,
            v: m1,
            p: p1,
        },
        PolyView::Add {
            k: k2,
            v: m2,
            p: p2,
        },
    ) = (p1.view(), p2.view())
    else {
        return SPolResult::mk(Poly::num(int(0)), int(0), Mon::unit(), int(0), Mon::unit());
    };
    let m = mon_lcm(m1, m2);
    let m1 = mon_div(&m, m1);
    let m2 = mon_div(&m, m2);
    let g = k1.nat_abs().gcd(&k2.nat_abs()).to_int();
    let c1 = k2.ediv(&g);
    let c2 = k1.neg().ediv(&g);
    let p1 = poly_mul_mon_c(p1.clone(), &c1, m1.clone(), char);
    let p2 = poly_mul_mon_c(p2.clone(), &c2, m2.clone(), char);
    let spol = poly_combine_c(p1, p2, char);
    SPolResult::mk(spol, c1, m1, c2, m2)
}

/// `Poly.degree p`: the degree of the leading monomial.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.degree", boxed)]
pub fn poly_degree(p: &Poly) -> Nat {
    match p.view() {
        PolyView::Num { .. } => nat(0),
        PolyView::Add { v, .. } => slean_init::tactics::init::grind::ring::comm_solver::degree(v),
    }
}

/// The terms of `p` (`k * m`), then its constant.
fn terms(mut p: &Poly) -> (Vec<(&Int, &Mon)>, &Int) {
    let mut ts = Vec::new();
    loop {
        match p.view() {
            PolyView::Num { k } => return (ts, k),
            PolyView::Add { k, v, p: rest } => {
                ts.push((k, v));
                p = rest;
            }
        }
    }
}

/// `Poly.numTerms p`: the number of monomials.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.numTerms", boxed)]
pub fn poly_num_terms(p: &Poly) -> Nat {
    nat(terms(p).0.len())
}

/// `Poly.divides p m`: whether `p`'s leading monomial divides `m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.divides", boxed)]
pub fn poly_divides(p: &Poly, m: &Mon) -> bool {
    match p.view() {
        PolyView::Num { .. } => true,
        PolyView::Add { v, .. } => mon_divides(v, m),
    }
}

/// `Poly.lc p`: the leading coefficient.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.lc", boxed)]
pub fn poly_lc(p: &Poly) -> Int {
    match p.view() {
        PolyView::Num { k } | PolyView::Add { k, .. } => k.clone(),
    }
}

/// `Poly.lm p`: the leading monomial.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.lm", boxed)]
pub fn poly_lm(p: &Poly) -> Mon {
    match p.view() {
        PolyView::Num { .. } => Mon::unit(),
        PolyView::Add { v, .. } => v.clone(),
    }
}

/// `Poly.isZero p`: whether `p` is `.num 0`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.isZero", boxed)]
pub fn poly_is_zero(p: &Poly) -> bool {
    matches!(p.view(), PolyView::Num { k } if *k == int(0))
}

/// `Poly.getConst p`: the constant term.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.getConst", boxed)]
pub fn poly_get_const(p: &Poly) -> Int {
    terms(p).1.clone()
}

/// `Poly.checkCoeffs p`: whether no monomial has coefficient 0.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.checkCoeffs", boxed)]
pub fn poly_check_coeffs(p: &Poly) -> bool {
    let zero = int(0);
    terms(p).0.iter().all(|(k, _)| **k != zero)
}

/// `Poly.checkNoUnitMon p`: whether no monomial is `.unit`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.checkNoUnitMon", boxed)]
pub fn poly_check_no_unit_mon(p: &Poly) -> bool {
    terms(p)
        .0
        .iter()
        .all(|(_, m)| !matches!(m.view(), MonView::Unit))
}

/// `Poly.gcdCoeffs p`: the gcd of the coefficients, the constant included.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.gcdCoeffs", boxed)]
pub fn poly_gcd_coeffs(p: &Poly) -> Nat {
    match p.view() {
        PolyView::Num { k } => k.nat_abs(),
        PolyView::Add { k, p, .. } => poly_gcd_coeffs_go(p, k.nat_abs()),
    }
}

/// `Poly.gcdCoeffs.go p acc` (private): the gcd of `acc` and the coefficients of `p`, stopping
/// at `1`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Poly.0.Lean.Grind.CommRing.Poly.gcdCoeffs.go",
    boxed
)]
pub fn poly_gcd_coeffs_go(p: &Poly, acc: Nat) -> Nat {
    let mut acc = acc;
    let mut cur = p;
    loop {
        if acc == nat(1) {
            return acc;
        }
        match cur.view() {
            PolyView::Num { k } => return acc.gcd(&k.nat_abs()),
            PolyView::Add { k, p, .. } => {
                acc = acc.gcd(&k.nat_abs());
                cur = p;
            }
        }
    }
}

/// `Poly.divConst p a`: each coefficient divided by `a` (`Int` division, `Int.ediv`).
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.divConst", boxed)]
pub fn poly_div_const(p: Poly, a: &Int) -> Poly {
    let (ts, c) = terms(&p);
    ts.into_iter()
        .rev()
        .fold(Poly::num(c.ediv(a)), |acc, (k, m)| {
            Poly::add(k.ediv(a), m.clone(), acc)
        })
}

/// `Mon.size m`: the number of powers.
fn mon_len(mut m: &Mon) -> usize {
    let mut n = 0;
    while let MonView::Mult { p: _, m: rest } = m.view() {
        n += 1;
        m = rest;
    }
    n
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.size", boxed)]
pub fn mon_size(m: &Mon) -> Nat {
    nat(mon_len(m))
}

/// `Poly.size p`: one per power and per term, plus one for the constant.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.size", boxed)]
pub fn poly_size(p: &Poly) -> Nat {
    nat(terms(p)
        .0
        .iter()
        .map(|(_, m)| mon_len(m) + 1)
        .sum::<usize>()
        + 1)
}

/// `Poly.length p`: the number of monomials.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.length", boxed)]
pub fn poly_length(p: &Poly) -> Nat {
    nat(terms(p).0.len())
}

/// `Poly.maxDegreeOf p x`: the largest exponent of `x` in `p`'s monomials.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.maxDegreeOf", boxed)]
pub fn poly_max_degree_of(p: &Poly, x: &Nat) -> Nat {
    poly_max_degree_of_go(x, p, nat(0))
}

/// `Poly.maxDegreeOf.go x p max` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Poly.0.Lean.Grind.CommRing.Poly.maxDegreeOf.go",
    boxed
)]
pub fn poly_max_degree_of_go(x: &Nat, p: &Poly, max: Nat) -> Nat {
    terms(p).0.iter().fold(max, |acc, (_, m)| {
        std::cmp::max(
            acc,
            slean_init::tactics::init::grind::ring::comm_solver::degree_of(m, x),
        )
    })
}

/// `Power.toExpr pw`: `x` or `x ^ k`.
pub fn power_to_expr(pw: &Power) -> Expr {
    let var = Expr::var(pw.x().clone());
    if *pw.k() == nat(1) {
        var
    } else {
        Expr::pow(var, pw.k().clone())
    }
}

/// `Mon.toExpr m`: the product of the powers, left-nested, or `1`.
pub fn mon_to_expr(m: &Mon) -> Expr {
    let MonView::Mult { p: pw, mut m } = m.view() else {
        return Expr::num(int(1));
    };
    let mut acc = power_to_expr(pw);
    while let MonView::Mult { p: pw, m: rest } = m.view() {
        acc = Expr::mul(acc, power_to_expr(pw));
        m = rest;
    }
    acc
}

/// `Poly.toExpr.goTerm k m`: `m` or `k * m`.
fn term_to_expr(k: &Int, m: &Mon) -> Expr {
    if *k == int(1) {
        mon_to_expr(m)
    } else {
        Expr::mul(Expr::num(k.clone()), mon_to_expr(m))
    }
}

/// `Poly.toExpr p`: the sum of the terms, left-nested, the constant last unless it is `0`.
pub fn poly_to_expr(p: &Poly) -> Expr {
    let (ts, c) = terms(p);
    let Some(((k, m), rest)) = ts.split_first() else {
        return Expr::num(c.clone());
    };
    let mut acc = term_to_expr(k, m);
    for (k, m) in rest {
        acc = Expr::add(acc, term_to_expr(k, m));
    }
    if *c == int(0) {
        acc
    } else {
        Expr::add(acc, Expr::num(c.clone()))
    }
}

// ----- C entries' signatures (their `#[lean_export]` attributes): owned arguments by value.

#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.lcm")]
pub fn entry_mon_lcm(m1: Mon, m2: Mon) -> Mon {
    mon_lcm(&m1, &m2)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.div")]
pub fn entry_mon_div(m1: Mon, m2: Mon) -> Mon {
    mon_div(&m1, &m2)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulConst'", boxed)]
pub fn entry_poly_mul_const_c(p: Poly, k: &Int, char: LOption<Nat>) -> Poly {
    poly_mul_const_c(p, k, &char)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMon'", boxed)]
pub fn entry_poly_mul_mon_c(p: Poly, k: &Int, m: Mon, char: LOption<Nat>) -> Poly {
    poly_mul_mon_c(p, k, m, &char)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.combine'")]
pub fn entry_poly_combine_c(p1: Poly, p2: Poly, char: LOption<Nat>) -> Poly {
    poly_combine_c(p1, p2, &char)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.spol")]
pub fn entry_poly_spol(p1: Poly, p2: Poly, char: LOption<Nat>) -> SPolResult {
    poly_spol(&p1, &p2, &char)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Power.toExpr")]
pub fn entry_power_to_expr(pw: Power) -> Expr {
    power_to_expr(&pw)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.toExpr")]
pub fn entry_mon_to_expr(m: Mon) -> Expr {
    mon_to_expr(&m)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.toExpr")]
pub fn entry_poly_to_expr(p: Poly) -> Expr {
    poly_to_expr(&p)
}

// ----- The `where` helpers' entries.

/// `Poly.numTerms.go p acc`: `acc` plus the number of monomials of `p`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Poly.0.Lean.Grind.CommRing.Poly.numTerms.go",
    boxed
)]
pub fn poly_num_terms_go(p: &Poly, acc: Nat) -> Nat {
    acc.add(&poly_num_terms(p))
}

/// `Mon.toExpr.go m acc`: `acc` times the powers of `m`, left-nested.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Poly.0.Lean.Grind.CommRing.Mon.toExpr.go")]
pub fn mon_to_expr_go(m: Mon, acc: Expr) -> Expr {
    let mut acc = acc;
    let mut m = m;
    loop {
        let next = match m.view() {
            MonView::Unit => return acc,
            MonView::Mult { p: pw, m: rest } => {
                acc = Expr::mul(acc, power_to_expr(pw));
                rest.clone()
            }
            _ => unreachable!("Mon has two constructors"),
        };
        m = next;
    }
}

/// `Poly.toExpr.goTerm k m`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Poly.0.Lean.Grind.CommRing.Poly.toExpr.goTerm"
)]
pub fn poly_to_expr_go_term(k: Int, m: Mon) -> Expr {
    term_to_expr(&k, &m)
}

/// `Poly.toExpr.go p acc`: `acc` plus the terms of `p`, left-nested, the constant last unless it
/// is `0`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Arith.Poly.0.Lean.Grind.CommRing.Poly.toExpr.go")]
pub fn poly_to_expr_go(p: Poly, acc: Expr) -> Expr {
    let mut acc = acc;
    let mut p = p;
    loop {
        let next = match p.view() {
            PolyView::Num { k } => {
                return if *k == int(0) {
                    acc
                } else {
                    Expr::add(acc, Expr::num(k.clone()))
                };
            }
            PolyView::Add { k, v: m, p: rest } => {
                acc = Expr::add(acc, term_to_expr(k, m));
                rest.clone()
            }
            _ => unreachable!("Poly has two constructors"),
        };
        p = next;
    }
}
