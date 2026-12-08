//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/Poly.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): monomial and polynomial operations of the commutative ring solver
//! (`Lean.Grind.CommRing`, whose types and core operations are in `Init.Grind.Ring.CommSolver`).
//!
//! On lean-types' handles (SAFETY.md): the entry points below still take raw pointers until IR's
//! `export!`, and the compiled operations are `import!`ed here until lean-calls has them.

use crate::entry::{boxed_obj, boxed_u8};
use lean_obj::ffi::{borrow, from_raw, into_raw};
use lean_obj::{Int, Nat};
use lean_types::Option as LOption;
use lean_types::init::grind::ring::comm_solver::{Expr, Mon, MonView, Poly, PolyView, Power};
use lean_types::lean::meta::sym::arith::poly::SPolResult;
use lean_types::prelude::*;
use slean_leanobj::compiled::O;
use std::cmp::Ordering;

const MODULE: &str = "Lean.Meta.Sym.Arith.Poly";

// `Init.Grind.Ring.CommSolver`, compiled.
lean_obj::import! {
    pub fn mul_const_c(k: &Int, p: Poly, c: Nat) -> Poly = "l_Lean_Grind_CommRing_Poly_mulConstC";
    pub fn mul_const(k: &Int, p: Poly) -> Poly = "l_Lean_Grind_CommRing_Poly_mulConst";
    pub fn mul_mon_c(k: &Int, m: Mon, p: Poly, c: Nat) -> Poly = "l_Lean_Grind_CommRing_Poly_mulMonC";
    pub fn mul_mon(k: &Int, m: Mon, p: Poly) -> Poly = "l_Lean_Grind_CommRing_Poly_mulMon";
    pub fn combine_c(p1: Poly, p2: Poly, c: Nat) -> Poly = "l_Lean_Grind_CommRing_Poly_combineC";
    pub fn combine(p1: Poly, p2: Poly) -> Poly = "l_Lean_Grind_CommRing_Poly_combine";
    pub fn mon_degree(m: &Mon) -> Nat = "l_Lean_Grind_CommRing_Mon_degree";
}

fn nat(n: usize) -> Nat {
    Nat::small(n)
}

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

/// `Mon.sharesVar m₁ m₂`: whether the monomials share a variable.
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
        Some(c) => mul_const_c(k, p, c.clone()),
        None => mul_const(k, p),
    }
}

/// `Poly.mulMon' p k m char?`.
pub fn poly_mul_mon_c(p: Poly, k: &Int, m: Mon, char: &LOption<Nat>) -> Poly {
    match char.get() {
        Some(c) => mul_mon_c(k, m, p, c.clone()),
        None => mul_mon(k, m, p),
    }
}

/// `Poly.combine' p₁ p₂ char?`.
pub fn poly_combine_c(p1: Poly, p2: Poly, char: &LOption<Nat>) -> Poly {
    match char.get() {
        Some(c) => combine_c(p1, p2, c.clone()),
        None => combine(p1, p2),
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
pub fn poly_degree(p: &Poly) -> Nat {
    match p.view() {
        PolyView::Num { .. } => nat(0),
        PolyView::Add { v, .. } => mon_degree(v),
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
pub fn poly_num_terms(p: &Poly) -> Nat {
    nat(terms(p).0.len())
}

/// `Poly.divides p m`: whether `p`'s leading monomial divides `m`.
pub fn poly_divides(p: &Poly, m: &Mon) -> bool {
    match p.view() {
        PolyView::Num { .. } => true,
        PolyView::Add { v, .. } => mon_divides(v, m),
    }
}

/// `Poly.lc p`: the leading coefficient.
pub fn poly_lc(p: &Poly) -> Int {
    match p.view() {
        PolyView::Num { k } | PolyView::Add { k, .. } => k.clone(),
    }
}

/// `Poly.lm p`: the leading monomial.
pub fn poly_lm(p: &Poly) -> Mon {
    match p.view() {
        PolyView::Num { .. } => Mon::unit(),
        PolyView::Add { v, .. } => v.clone(),
    }
}

/// `Poly.isZero p`: whether `p` is `.num 0`.
pub fn poly_is_zero(p: &Poly) -> bool {
    matches!(p.view(), PolyView::Num { k } if *k == int(0))
}

/// `Poly.getConst p`: the constant term.
pub fn poly_get_const(p: &Poly) -> Int {
    terms(p).1.clone()
}

/// `Poly.checkCoeffs p`: whether no monomial has coefficient 0.
pub fn poly_check_coeffs(p: &Poly) -> bool {
    let zero = int(0);
    terms(p).0.iter().all(|(k, _)| **k != zero)
}

/// `Poly.checkNoUnitMon p`: whether no monomial is `.unit`.
pub fn poly_check_no_unit_mon(p: &Poly) -> bool {
    terms(p)
        .0
        .iter()
        .all(|(_, m)| !matches!(m.view(), MonView::Unit))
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

pub fn mon_size(m: &Mon) -> Nat {
    nat(mon_len(m))
}

/// `Poly.size p`: one per power and per term, plus one for the constant.
pub fn poly_size(p: &Poly) -> Nat {
    nat(terms(p)
        .0
        .iter()
        .map(|(_, m)| mon_len(m) + 1)
        .sum::<usize>()
        + 1)
}

/// `Poly.length p`: the number of monomials.
pub fn poly_length(p: &Poly) -> Nat {
    nat(terms(p).0.len())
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

slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Mon.sharesVar",
    fn l_Lean_Grind_CommRing_Mon_sharesVar(a: O, c: O) -> u8, owned [], u8::from(mon_shares_var(borrow(&a), borrow(&c))));
boxed_u8!(l_Lean_Grind_CommRing_Mon_sharesVar___boxed, l_Lean_Grind_CommRing_Mon_sharesVar, (a, c), dec: [a, c]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Mon.lcm",
    fn l_Lean_Grind_CommRing_Mon_lcm(a: O, c: O) -> O, owned [a, c],
    into_raw(mon_lcm(&from_raw::<Mon>(a), &from_raw::<Mon>(c))));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Mon.divides",
    fn l_Lean_Grind_CommRing_Mon_divides(a: O, c: O) -> u8, owned [], u8::from(mon_divides(borrow(&a), borrow(&c))));
boxed_u8!(l_Lean_Grind_CommRing_Mon_divides___boxed, l_Lean_Grind_CommRing_Mon_divides, (a, c), dec: [a, c]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Mon.div",
    fn l_Lean_Grind_CommRing_Mon_div(a: O, c: O) -> O, owned [a, c],
    into_raw(mon_div(&from_raw::<Mon>(a), &from_raw::<Mon>(c))));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Mon.coprime",
    fn l_Lean_Grind_CommRing_Mon_coprime(a: O, c: O) -> u8, owned [], u8::from(mon_coprime(borrow(&a), borrow(&c))));
boxed_u8!(l_Lean_Grind_CommRing_Mon_coprime___boxed, l_Lean_Grind_CommRing_Mon_coprime, (a, c), dec: [a, c]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.mulConst'",
    fn l_Lean_Grind_CommRing_Poly_mulConst_x27(p: O, k: O, c: O) -> O, owned [p, c],
    into_raw(poly_mul_const_c(from_raw(p), borrow(&k), &from_raw(c))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_mulConst_x27___boxed, l_Lean_Grind_CommRing_Poly_mulConst_x27, (p, k, c), dec: [k]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.mulMon'",
    fn l_Lean_Grind_CommRing_Poly_mulMon_x27(p: O, k: O, m: O, c: O) -> O, owned [p, m, c],
    into_raw(poly_mul_mon_c(from_raw(p), borrow(&k), from_raw(m), &from_raw(c))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_mulMon_x27___boxed, l_Lean_Grind_CommRing_Poly_mulMon_x27, (p, k, m, c), dec: [k]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.combine'",
    fn l_Lean_Grind_CommRing_Poly_combine_x27(p: O, q: O, c: O) -> O, owned [p, q, c],
    into_raw(poly_combine_c(from_raw(p), from_raw(q), &from_raw(c))));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.spol",
    fn l_Lean_Grind_CommRing_Poly_spol(p: O, q: O, c: O) -> O, owned [p, q, c],
    into_raw(poly_spol(&from_raw::<Poly>(p), &from_raw::<Poly>(q), &from_raw(c))));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.degree",
    fn l_Lean_Grind_CommRing_Poly_degree(p: O) -> O, owned [], into_raw(poly_degree(borrow(&p))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_degree___boxed, l_Lean_Grind_CommRing_Poly_degree, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.numTerms",
    fn l_Lean_Grind_CommRing_Poly_numTerms(p: O) -> O, owned [], into_raw(poly_num_terms(borrow(&p))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_numTerms___boxed, l_Lean_Grind_CommRing_Poly_numTerms, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.divides",
    fn l_Lean_Grind_CommRing_Poly_divides(p: O, m: O) -> u8, owned [], u8::from(poly_divides(borrow(&p), borrow(&m))));
boxed_u8!(l_Lean_Grind_CommRing_Poly_divides___boxed, l_Lean_Grind_CommRing_Poly_divides, (p, m), dec: [p, m]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.lc",
    fn l_Lean_Grind_CommRing_Poly_lc(p: O) -> O, owned [], into_raw(poly_lc(borrow(&p))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_lc___boxed, l_Lean_Grind_CommRing_Poly_lc, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.lm",
    fn l_Lean_Grind_CommRing_Poly_lm(p: O) -> O, owned [], into_raw(poly_lm(borrow(&p))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_lm___boxed, l_Lean_Grind_CommRing_Poly_lm, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.isZero",
    fn l_Lean_Grind_CommRing_Poly_isZero(p: O) -> u8, owned [], u8::from(poly_is_zero(borrow(&p))));
boxed_u8!(l_Lean_Grind_CommRing_Poly_isZero___boxed, l_Lean_Grind_CommRing_Poly_isZero, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.getConst",
    fn l_Lean_Grind_CommRing_Poly_getConst(p: O) -> O, owned [], into_raw(poly_get_const(borrow(&p))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_getConst___boxed, l_Lean_Grind_CommRing_Poly_getConst, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.checkCoeffs",
    fn l_Lean_Grind_CommRing_Poly_checkCoeffs(p: O) -> u8, owned [], u8::from(poly_check_coeffs(borrow(&p))));
boxed_u8!(l_Lean_Grind_CommRing_Poly_checkCoeffs___boxed, l_Lean_Grind_CommRing_Poly_checkCoeffs, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.checkNoUnitMon",
    fn l_Lean_Grind_CommRing_Poly_checkNoUnitMon(p: O) -> u8, owned [], u8::from(poly_check_no_unit_mon(borrow(&p))));
boxed_u8!(l_Lean_Grind_CommRing_Poly_checkNoUnitMon___boxed, l_Lean_Grind_CommRing_Poly_checkNoUnitMon, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Mon.size",
    fn l_Lean_Grind_CommRing_Mon_size(m: O) -> O, owned [], into_raw(mon_size(borrow(&m))));
boxed_obj!(l_Lean_Grind_CommRing_Mon_size___boxed, l_Lean_Grind_CommRing_Mon_size, (m), dec: [m]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.size",
    fn l_Lean_Grind_CommRing_Poly_size(p: O) -> O, owned [], into_raw(poly_size(borrow(&p))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_size___boxed, l_Lean_Grind_CommRing_Poly_size, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.length",
    fn l_Lean_Grind_CommRing_Poly_length(p: O) -> O, owned [], into_raw(poly_length(borrow(&p))));
boxed_obj!(l_Lean_Grind_CommRing_Poly_length___boxed, l_Lean_Grind_CommRing_Poly_length, (p), dec: [p]);
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Power.toExpr",
    fn l_Lean_Grind_CommRing_Power_toExpr(pw: O) -> O, owned [pw], into_raw(power_to_expr(&from_raw::<Power>(pw))));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Mon.toExpr",
    fn l_Lean_Grind_CommRing_Mon_toExpr(m: O) -> O, owned [m], into_raw(mon_to_expr(&from_raw::<Mon>(m))));
slean_leanobj::entry!(MODULE, "Lean.Grind.CommRing.Poly.toExpr",
    fn l_Lean_Grind_CommRing_Poly_toExpr(p: O) -> O, owned [p], into_raw(poly_to_expr(&from_raw::<Poly>(p))));

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_Arith_Poly, meta_initialize_Lean_Meta_Sym_Arith_Poly, initialize_Lean_Meta_Sym_Arith_Poly;
    imports: [
        Init_Grind_Ring_CommSolver: runtime_initialize_Init_Grind_Ring_CommSolver, initialize_Init_Grind_Ring_CommSolver,
        Init_Data_Nat_Gcd: runtime_initialize_Init_Data_Nat_Gcd, initialize_Init_Data_Nat_Gcd,
        Init_Data_Nat_Lemmas: runtime_initialize_Init_Data_Nat_Lemmas, initialize_Init_Data_Nat_Lemmas,
        Init_Data_Nat_Internal_Linear: runtime_initialize_Init_Data_Nat_Internal_Linear, initialize_Init_Data_Nat_Internal_Linear,
        Init_WFTactics: runtime_initialize_Init_WFTactics, initialize_Init_WFTactics,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Grind_CommRing_Mon_sharesVar as *const (),
        l_Lean_Grind_CommRing_Mon_sharesVar___boxed as *const (),
        l_Lean_Grind_CommRing_Mon_lcm as *const (),
        l_Lean_Grind_CommRing_Mon_divides as *const (),
        l_Lean_Grind_CommRing_Mon_divides___boxed as *const (),
        l_Lean_Grind_CommRing_Mon_div as *const (),
        l_Lean_Grind_CommRing_Mon_coprime as *const (),
        l_Lean_Grind_CommRing_Mon_coprime___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_mulConst_x27 as *const (),
        l_Lean_Grind_CommRing_Poly_mulConst_x27___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_mulMon_x27 as *const (),
        l_Lean_Grind_CommRing_Poly_mulMon_x27___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_combine_x27 as *const (),
        l_Lean_Grind_CommRing_Poly_spol as *const (),
        l_Lean_Grind_CommRing_Poly_degree as *const (),
        l_Lean_Grind_CommRing_Poly_degree___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_numTerms as *const (),
        l_Lean_Grind_CommRing_Poly_numTerms___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_divides as *const (),
        l_Lean_Grind_CommRing_Poly_divides___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_lc as *const (),
        l_Lean_Grind_CommRing_Poly_lc___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_lm as *const (),
        l_Lean_Grind_CommRing_Poly_lm___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_isZero as *const (),
        l_Lean_Grind_CommRing_Poly_isZero___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_getConst as *const (),
        l_Lean_Grind_CommRing_Poly_getConst___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_checkCoeffs as *const (),
        l_Lean_Grind_CommRing_Poly_checkCoeffs___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_checkNoUnitMon as *const (),
        l_Lean_Grind_CommRing_Poly_checkNoUnitMon___boxed as *const (),
        l_Lean_Grind_CommRing_Mon_size as *const (),
        l_Lean_Grind_CommRing_Mon_size___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_size as *const (),
        l_Lean_Grind_CommRing_Poly_size___boxed as *const (),
        l_Lean_Grind_CommRing_Poly_length as *const (),
        l_Lean_Grind_CommRing_Poly_length___boxed as *const (),
        l_Lean_Grind_CommRing_Power_toExpr as *const (),
        l_Lean_Grind_CommRing_Mon_toExpr as *const (),
        l_Lean_Grind_CommRing_Poly_toExpr as *const (),
        runtime_initialize_Lean_Meta_Sym_Arith_Poly as *const (),
        meta_initialize_Lean_Meta_Sym_Arith_Poly as *const (),
        initialize_Lean_Meta_Sym_Arith_Poly as *const (),
    ]
}
