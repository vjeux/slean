//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/Norm.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), the parts that choose and state the certificates: the kernel cost
//! models (`summands`, `combineSteps`, `certCost`, `useBalanced`), the arguments of the packed and
//! Kronecker certificates (`packedBase`, `ofPackedPoly`, `packedBal`, `kronArgs?`, …), the
//! stepwise certificates of large products (`denoteSteps?`), and the linear `Int` terms of
//! `simp +arith` (`toLinearExpr?`, `ofLinearExpr`). All pure: the `NormM` code in `norm.rs` calls
//! them.

use crate::data::vocab::expr::mk_raw_nat_lit;
use crate::sym::arith::kronecker::{
    expr_deg_b, expr_deg_s, expr_lin_code, expr_lin_s, expr_majorant, expr_max_code,
    kron_exponent_q, kron_lin_exponent_q,
};
use crate::sym::arith::poly::poly_length;
use crate::sym::arith::to_expr::{int_to_expr, mk_int_lit_k, of_mon, of_ring_expr};
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{
    Expr as RingExpr, ExprView, Mon, MonView, Poly, PolyApi as _, PolyView,
};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::prelude::*;
use slean_init::tactics::init::grind::ring::comm_solver as cs;
use std::collections::HashMap;

crate::name! {
    EQ_REFL = "Eq.refl",
    INT = "Int",
    LIST = "List",
    LIST_NIL = "List.nil",
    LIST_CONS = "List.cons",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    POLY = "Lean.Grind.CommRing.Poly",
    POLY_NUM = "Lean.Grind.CommRing.Poly.num",
    POLY_ADD = "Lean.Grind.CommRing.Poly.add",
    PPOLY = "Lean.Grind.CommRing.PPoly",
    PPOLY_NUM = "Lean.Grind.CommRing.PPoly.num",
    PPOLY_ADD = "Lean.Grind.CommRing.PPoly.add",
    KRON_LIN_EVAL_K = "Lean.Grind.CommRing.Expr.kronLinEval_k",
    KRON_EVAL_K = "Lean.Grind.CommRing.Expr.kronEval_k",
    DENOTE_MUL_OF_TERMS = "Lean.Grind.CommRing.Expr.denote_mul_of_terms",
    DENOTE_S_MUL_OF_TERMS = "Lean.Grind.CommRing.Expr.denoteS_mul_of_terms",
    DENOTE_MUL_OF_TERMS_C = "Lean.Grind.CommRing.Expr.denote_mul_of_termsC",
    DENOTE_POW_ONE_OF = "Lean.Grind.CommRing.Expr.denote_pow_one_of",
    DENOTE_S_POW_ONE_OF = "Lean.Grind.CommRing.Expr.denoteS_pow_one_of",
    DENOTE_POW_SUCC_OF_TERMS = "Lean.Grind.CommRing.Expr.denote_pow_succ_of_terms",
    DENOTE_S_POW_SUCC_OF_TERMS = "Lean.Grind.CommRing.Expr.denoteS_pow_succ_of_terms",
    DENOTE_POW_SUCC_OF_TERMS_C = "Lean.Grind.CommRing.Expr.denote_pow_succ_of_termsC",
    DENOTE_ADD_OF = "Lean.Grind.CommRing.Expr.denote_add_of",
    DENOTE_S_ADD_OF = "Lean.Grind.CommRing.Expr.denoteS_add_of",
    DENOTE_ADD_OF_C = "Lean.Grind.CommRing.Expr.denote_add_ofC",
    DENOTE_SUB_OF = "Lean.Grind.CommRing.Expr.denote_sub_of",
    DENOTE_SUB_OF_C = "Lean.Grind.CommRing.Expr.denote_sub_ofC",
    DENOTE_NEG_OF = "Lean.Grind.CommRing.Expr.denote_neg_of",
    DENOTE_NEG_OF_C = "Lean.Grind.CommRing.Expr.denote_neg_ofC",
    DENOTE_EQ_OF_TO_POLY_X = "Lean.Grind.CommRing.Expr.denote_eq_of_toPolyX",
    DENOTE_S_EQ_OF_TO_POLY_SX = "Lean.Grind.CommRing.Expr.denoteS_eq_of_toPolySX",
    DENOTE_EQ_OF_TO_POLY_XC = "Lean.Grind.CommRing.Expr.denote_eq_of_toPolyXC",
    LIN_NUM = "Int.Internal.Linear.Expr.num",
    LIN_VAR = "Int.Internal.Linear.Expr.var",
    LIN_NEG = "Int.Internal.Linear.Expr.neg",
    LIN_ADD = "Int.Internal.Linear.Expr.add",
    LIN_SUB = "Int.Internal.Linear.Expr.sub",
    LIN_MUL_L = "Int.Internal.Linear.Expr.mulL",
    LIN_MUL_R = "Int.Internal.Linear.Expr.mulR",
}

/// `mkConst n us`.
fn cl(n: &Name, us: &[&Level]) -> Expr {
    let l = us.iter().rev().fold(lean_types::List::nil(), |l, u| {
        lean_types::List::cons((*u).clone(), l)
    });
    Expr::r#const(n.clone(), l)
}

/// `mkAppN f args`.
fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `Level.succ .zero`.
fn level_one() -> Level {
    Level::succ(Level::zero())
}

/// `toExpr b` for `b : Bool`.
pub fn bool_expr(b: bool) -> Expr {
    cl(if b { BOOL_TRUE.get() } else { BOOL_FALSE.get() }, &[])
}

/// `toExpr e` for `e : CommRing.Expr`.
pub fn re_expr(e: &RingExpr) -> Expr {
    of_ring_expr(e.clone())
}

/// `eagerReflBoolTrue`.
pub fn eager_refl_bool_true() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

/// `mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Int) v`.
pub fn refl_int(v: Expr) -> Expr {
    app(
        cl(EQ_REFL.get(), &[&level_one()]),
        &[&cl(INT.get(), &[]), &v],
    )
}

/// `mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Grind.CommRing.Poly) pE`.
pub fn refl_poly(p_e: &Expr) -> Expr {
    app(
        cl(EQ_REFL.get(), &[&level_one()]),
        &[&cl(POLY.get(), &[]), p_e],
    )
}

/// `max a b` of naturals.
fn nat_max(a: Nat, b: Nat) -> Nat {
    if a <= b { b } else { a }
}

/// `n` as a `u64`, saturated (the counts and lengths of the cost models).
fn sat_u64(n: &Nat) -> u64 {
    n.to_u64().unwrap_or(u64::MAX)
}

/// `Poly.length p` as a `u64`.
pub fn len(p: &Poly) -> u64 {
    sat_u64(&poly_length(p))
}

/// `.num 0` matches.
fn is_zero_num(p: &Poly) -> bool {
    matches!(p.view(), PolyView::Num { k } if *k == Int::from_i64(0))
}

/// `k ^ n` of an integer.
fn int_pow(k: &Int, n: &Nat) -> Int {
    let m = k.nat_abs().pow(n).to_int();
    if *k < Int::from_i64(0) && n.modulo(&Nat::small(2)) == Nat::small(1) {
        m.neg()
    } else {
        m
    }
}

/// `summands e`: the number of summands of the sum or difference `e`, and the largest such number
/// in `e`.
pub fn summands(e: &RingExpr) -> (u64, u64) {
    match e.view() {
        ExprView::Add { a, b } | ExprView::Sub { a, b } => {
            let (n1, m1) = summands(a);
            let (n2, m2) = summands(b);
            let n = n1.saturating_add(n2);
            (n, n.max(m1.max(m2)))
        }
        ExprView::Neg { a } => summands(a),
        ExprView::Mul { a, b } => {
            let (_, m1) = summands(a);
            let (_, m2) = summands(b);
            (1, m1.max(m2))
        }
        ExprView::Pow { a, .. } => (1, summands(a).1),
        _ => (1, 1),
    }
}

/// `combineSteps p₁ p₂ n`: `n` plus the number of monomial comparisons of `Poly.combine p₁ p₂`.
pub fn combine_steps(p1: &Poly, p2: &Poly, mut n: u64) -> u64 {
    let (mut p1, mut p2) = (p1, p2);
    loop {
        match (p1.view(), p2.view()) {
            (PolyView::Add { v: m1, p: q1, .. }, PolyView::Add { v: m2, p: q2, .. }) => {
                match cs::grevlex(m1, m2) {
                    2 => p1 = q1,
                    0 => p2 = q2,
                    _ => {
                        p1 = q1;
                        p2 = q2;
                    }
                }
                n += 1;
            }
            _ => return n,
        }
    }
}

/// `CertCost`: the kernel cost model of the certificates, the monomial comparisons of the
/// additions of `Expr.toPoly_k` (`steps`) and of `Expr.toPolyB_k` (`bal_steps`) with the number
/// of polynomials it adds as lists (`items`).
#[derive(Clone, Copy, Default)]
pub struct CertCost {
    pub steps: u64,
    pub bal_steps: u64,
    pub items: u64,
}

/// `sumBSteps ps n`: `Poly.sumB_k`, adding `ps` pairwise level by level, its comparisons added to
/// `n`.
pub fn sum_b_steps(mut ps: Vec<Poly>, mut n: u64) -> (Poly, u64) {
    loop {
        match ps.len() {
            0 => return (Poly::num(Int::from_i64(0)), n),
            1 => return (ps.pop().expect("one polynomial"), n),
            _ => {
                let mut acc = Vec::with_capacity(ps.len().div_ceil(2));
                let mut it = ps.into_iter();
                while let Some(a) = it.next() {
                    match it.next() {
                        Some(b) => {
                            n += combine_steps(&a, &b, 0);
                            acc.push(cs::combine(a, b));
                        }
                        None => acc.push(a),
                    }
                }
                ps = acc;
            }
        }
    }
}

/// `mulTerms p₁ p₂`: the partial products of `p₁ * p₂`, as `Poly.mulTerms_k`.
pub fn mul_terms(p1: &Poly, p2: &Poly) -> Vec<Poly> {
    let mut out = Vec::new();
    let mut p1 = p1;
    loop {
        match p1.view() {
            PolyView::Num { k } => {
                out.push(cs::mul_const(k, p2.clone()));
                return out;
            }
            PolyView::Add { k, v: m, p: rest } => {
                out.push(cs::mul_mon(k, m.clone(), p2.clone()));
                p1 = rest;
            }
        }
    }
}

/// `mulSteps p₁ p₂ n`: `Poly.mul p₁ p₂` (`Poly.mul_k`), its comparisons added to `n`.
pub fn mul_steps(p1: &Poly, p2: &Poly, n: u64) -> (Poly, u64) {
    mul_terms(p1, p2)
        .into_iter()
        .fold((Poly::num(Int::from_i64(0)), n), |(acc, n), q| {
            let n = n + combine_steps(&acc, &q, 0);
            (cs::combine(acc, q), n)
        })
}

/// `mulBSteps p₁ p₂ n items`: `Poly.mulB_k p₁ p₂`, its comparisons added to `n` and its partial
/// products to `items`.
pub fn mul_b_steps(p1: &Poly, p2: &Poly, n: u64, items: u64) -> (Poly, u64, u64) {
    if let PolyView::Num { k } = p1.view() {
        return (cs::mul_const(k, p2.clone()), n, items);
    }
    if let PolyView::Num { k } = p2.view() {
        return (cs::mul_const(k, p1.clone()), n, items);
    }
    if let PolyView::Add { k, v: m, p: rest } = p1.view()
        && is_zero_num(rest)
    {
        return (cs::mul_mon(k, m.clone(), p2.clone()), n, items);
    }
    if let PolyView::Add { k, v: m, p: rest } = p2.view()
        && is_zero_num(rest)
    {
        return (cs::mul_mon(k, m.clone(), p1.clone()), n, items);
    }
    let ts = mul_terms(p1, p2);
    let count = ts.len() as u64;
    let (p, n) = sum_b_steps(ts, n);
    (p, n, items + count)
}

/// `powAtom? a k`: the polynomial of `a ^ k` when `a` is a numeral or a variable (or `k = 0`).
pub fn pow_atom_q(a: &RingExpr, k: &Nat) -> Option<Poly> {
    use lean_types::init::grind::ring::comm_solver::{MonApi as _, Power, PowerApi as _};
    if k.is_zero() {
        return Some(Poly::num(Int::from_i64(1)));
    }
    match a.view() {
        ExprView::Num { k: n } | ExprView::IntCast { k: n } => Some(Poly::num(int_pow(n, k))),
        ExprView::NatCast { k: n } => Some(Poly::num(int_pow(&n.to_int(), k))),
        ExprView::Var { i } => Some(cs::of_mon(Mon::mult(
            Power::mk(i.clone(), k.clone()),
            Mon::unit(),
        ))),
        _ => None,
    }
}

/// `oldSteps e n`: the polynomial of `e` and the comparisons of `Expr.toPoly_k` (`Poly.mul`,
/// `Poly.pow`), added to `n`.
pub fn old_steps(e: &RingExpr, n: u64) -> (Poly, u64) {
    match e.view() {
        ExprView::Num { k } | ExprView::IntCast { k } => (Poly::num(k.clone()), n),
        ExprView::NatCast { k } => (Poly::num(k.to_int()), n),
        ExprView::Var { i } => (cs::poly_of_var(i.clone()), n),
        ExprView::Neg { a } => {
            let (p, n) = old_steps(a, n);
            (cs::mul_const(&Int::from_i64(-1), p), n)
        }
        ExprView::Add { a, b } => {
            let (pa, n) = old_steps(a, n);
            let (pb, n) = old_steps(b, n);
            let n = n + combine_steps(&pa, &pb, 0);
            (cs::combine(pa, pb), n)
        }
        ExprView::Sub { a, b } => {
            let (pa, n) = old_steps(a, n);
            let (pb, n) = old_steps(b, n);
            let pb = cs::mul_const(&Int::from_i64(-1), pb);
            let n = n + combine_steps(&pa, &pb, 0);
            (cs::combine(pa, pb), n)
        }
        ExprView::Mul { a, b } => {
            let (pa, n) = old_steps(a, n);
            let (pb, n) = old_steps(b, n);
            mul_steps(&pa, &pb, n)
        }
        ExprView::Pow { a, k } => {
            if let Some(p) = pow_atom_q(a, k) {
                return (p, n);
            }
            let (pa, n) = old_steps(a, n);
            let reps = sat_u64(k).saturating_sub(1);
            (0..reps).fold((pa.clone(), n), |(acc, n), _| mul_steps(&pa, &acc, n))
        }
    }
}

/// `balSummands e neg acc n items`: the summands of `e` (negated if `neg`) prepended to `acc`
/// (here pushed, `acc` read backwards), as `Expr.sumsB_k`, with the comparisons and the
/// polynomials added as lists by `Expr.toPolyB_k`.
fn bal_summands(e: &RingExpr, neg: bool, acc: &mut Vec<Poly>, n: u64, items: u64) -> (u64, u64) {
    match e.view() {
        ExprView::Add { a, b } => {
            let (n, items) = bal_summands(b, neg, acc, n, items);
            bal_summands(a, neg, acc, n, items)
        }
        ExprView::Sub { a, b } => {
            let (n, items) = bal_summands(b, !neg, acc, n, items);
            bal_summands(a, neg, acc, n, items)
        }
        ExprView::Neg { a } => bal_summands(a, !neg, acc, n, items),
        _ => {
            let (p, n, items) = bal_leaf(e, n, items);
            acc.push(if neg {
                cs::mul_const(&Int::from_i64(-1), p)
            } else {
                p
            });
            (n, items + 1)
        }
    }
}

/// `balSummands.balLeaf e n items`: the polynomial of a summand, which is not a sum, difference
/// or negation.
fn bal_leaf(e: &RingExpr, n: u64, items: u64) -> (Poly, u64, u64) {
    match e.view() {
        ExprView::Num { k } | ExprView::IntCast { k } => (Poly::num(k.clone()), n, items),
        ExprView::NatCast { k } => (Poly::num(k.to_int()), n, items),
        ExprView::Var { i } => (cs::poly_of_var(i.clone()), n, items),
        ExprView::Mul { a, b } => {
            let (pa, n, items) = bal_poly(a, n, items);
            let (pb, n, items) = bal_poly(b, n, items);
            mul_b_steps(&pa, &pb, n, items)
        }
        ExprView::Pow { a, k } => {
            if let Some(p) = pow_atom_q(a, k) {
                return (p, n, items);
            }
            let (pa, n, items) = bal_poly(a, n, items);
            let reps = sat_u64(k).saturating_sub(1);
            (0..reps).fold((pa.clone(), n, items), |(acc, n, items), _| {
                mul_b_steps(&pa, &acc, n, items)
            })
        }
        _ => (Poly::num(Int::from_i64(0)), n, items),
    }
}

/// `balSummands.balPoly e n items`: `Expr.toPolyB_k`.
fn bal_poly(e: &RingExpr, n: u64, items: u64) -> (Poly, u64, u64) {
    let mut ps = Vec::new();
    let (n, items) = bal_summands(e, false, &mut ps, n, items);
    ps.reverse();
    let (p, n) = sum_b_steps(ps, n);
    (p, n, items)
}

/// `certCost e`: the cost model of the certificates for `e`.
pub fn cert_cost(e: &RingExpr) -> CertCost {
    let (_, steps) = old_steps(e, 0);
    let (_, bal_steps, items) = bal_poly(e, 0, 0);
    CertCost {
        steps,
        bal_steps,
        items,
    }
}

/// `isSmallSum re size`: small polynomials (`size` monomials) and short sums.
pub fn is_small_sum(re: &RingExpr, size: u64) -> bool {
    size < 32 && summands(re).1 < 12
}

/// `useBalanced re size`: the kernel should compute the polynomial of `re` with `Expr.toPolyB_k`
/// instead of `Expr.toPoly_k`. Small polynomials and short sums use `Expr.toPoly_k`; otherwise
/// the comparisons of both are counted, a polynomial added as a list costing about half a
/// comparison.
pub fn use_balanced(re: &RingExpr, size: u64) -> bool {
    if is_small_sum(re, size) {
        return false;
    }
    let c = cert_cost(re);
    2u64.saturating_mul(c.bal_steps).saturating_add(c.items) < 2u64.saturating_mul(c.steps)
}

/// `isLargeProduct m n`: a product of polynomials with `m` and `n` monomials that `denoteSteps`
/// states stepwise.
pub fn is_large_product(m: u64, n: u64) -> bool {
    m >= 2 && n >= 2 && m.saturating_mul(n) >= 64
}

/// `hasProduct e`: `e` has a product or a power, a candidate for `denoteSteps`.
pub fn has_product(e: &RingExpr) -> bool {
    match e.view() {
        ExprView::Mul { .. } | ExprView::Pow { .. } => true,
        ExprView::Add { a, b } | ExprView::Sub { a, b } => has_product(a) || has_product(b),
        ExprView::Neg { a } => has_product(a),
        _ => false,
    }
}

/// `packedBase l r`: the base of the packed certificates for `l` and `r`, larger than every
/// degree.
pub fn packed_base(l: &RingExpr, r: &RingExpr) -> Nat {
    nat_max(
        Nat::small(2),
        nat_max(expr_deg_b(l), expr_deg_b(r)).add(&Nat::small(1)),
    )
}

/// `kronMaxBits` (private): the largest number of bits of the values at the point in the Kronecker
/// certificates.
const KRON_MAX_BITS: u64 = 1_000_000;

lean_obj::lean_const! {
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.kronMaxBits",
        module = "Lean.Meta.Sym.Arith.Norm"
    )]
    pub c_kron_max_bits "_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.kronMaxBits" = {
        lean_obj::cst::nat(KRON_MAX_BITS)
    }
}

/// `kronMaxBits` as a `Nat`.
pub fn kron_max_bits() -> Nat {
    Nat::from_u64(KRON_MAX_BITS)
}

/// `ofPackedPoly.code B m`: `Σ kᵢ * B ^ xᵢ`.
fn packed_code(b: &Nat, m: &Mon) -> Nat {
    let mut r = Nat::small(0);
    let mut m = m;
    let mut terms = Vec::new();
    while let MonView::Mult { p: pw, m: rest } = m.view() {
        terms.push(pw.k().mul(&b.pow(pw.x())));
        m = rest;
    }
    // `pw.k * B ^ pw.x + code m`: the sum from the last power.
    for t in terms.into_iter().rev() {
        r = t.add(&r);
    }
    r
}

/// `ofPackedPoly B p`: `p` as a `Grind.CommRing.PPoly` in base `B`, with the same order of terms.
pub fn of_packed_poly(b: &Nat, p: &Poly) -> Expr {
    let mut terms = Vec::new();
    let mut p = p;
    let last = loop {
        match p.view() {
            PolyView::Num { k } => break app(cl(PPOLY_NUM.get(), &[]), &[&mk_int_lit_k(k)]),
            PolyView::Add { k, v: m, p: rest } => {
                terms.push((k, m));
                p = rest;
            }
        }
    };
    terms.into_iter().rev().fold(last, |acc, (k, m)| {
        app(
            cl(PPOLY_ADD.get(), &[]),
            &[
                &mk_int_lit_k(k),
                &mk_raw_nat_lit(cs::degree(m)),
                &mk_raw_nat_lit(packed_code(b, m)),
                &acc,
            ],
        )
    })
}

/// `addSummands e acc`: the summands of `e` through additions, subtractions and negations.
fn add_summands(e: &RingExpr, acc: &mut Vec<RingExpr>) {
    match e.view() {
        ExprView::Add { a, b } | ExprView::Sub { a, b } => {
            add_summands(a, acc);
            add_summands(b, acc);
        }
        ExprView::Neg { a } => add_summands(a, acc),
        _ => acc.push(e.clone()),
    }
}

/// `packedBal.lastMon? p`: the last monomial of `p`.
fn last_mon_q(p: &Poly) -> Option<&Mon> {
    let mut p = p;
    let mut last = None;
    while let PolyView::Add { v: m, p: rest, .. } = p.view() {
        last = Some(m);
        p = rest;
    }
    last
}

/// `packedBal.countGt p m n`: `n` plus the number of leading terms of `p` greater than `m`.
fn count_gt(p: &Poly, m: &Mon, mut n: u64) -> u64 {
    let mut p = p;
    while let PolyView::Add { v: m2, p: rest, .. } = p.view() {
        if cs::grevlex(m2, m) != 2 {
            break;
        }
        n += 1;
        p = rest;
    }
    n
}

/// `packedBal e`: the kernel should compute the polynomial of `e` with `Expr.toPPB_k` instead of
/// `Expr.toPP_k`, whose additions of the summands from the right into an accumulator cost a
/// quadratic number of comparisons for a sum in increasing order.
pub fn packed_bal(e: &RingExpr) -> bool {
    let mut ss = Vec::new();
    add_summands(e, &mut ss);
    if ss.len() < 8 {
        return false;
    }
    let mut acc = Poly::num(Int::from_i64(0));
    let mut acc_cost: u64 = 0;
    let mut total: u64 = 0;
    for s in ss.iter().rev() {
        let p = cs::to_poly(s.clone());
        let l = len(&p);
        total += l;
        acc_cost += l + match last_mon_q(&p) {
            Some(m) => count_gt(&acc, m, 0),
            None => 0,
        };
        acc = cs::combine(p, acc);
    }
    let log2 = (ss.len() as u64).ilog2() as u64;
    acc_cost > total.saturating_mul(log2 + 2)
}

/// `mkPackedProof h l r p bal₁ bal₂`: `h` applied to the arguments `B bal₁ bal₂ l r p hB h₁ h₂`
/// of the packed certificates (`Expr.eq_of_toPPX_eq`) for `l` and `r` with polynomial `p`.
pub fn mk_packed_proof(
    h: Expr,
    l: &RingExpr,
    r: &RingExpr,
    p: &Poly,
    bal1: bool,
    bal2: bool,
) -> Expr {
    let b = packed_base(l, r);
    let p_e = of_packed_poly(&b, p);
    let refl = app(
        cl(EQ_REFL.get(), &[&level_one()]),
        &[&cl(PPOLY.get(), &[]), &p_e],
    );
    app(
        h,
        &[
            &mk_raw_nat_lit(b),
            &bool_expr(bal1),
            &bool_expr(bal2),
            &re_expr(l),
            &re_expr(r),
            &p_e,
            &eager_refl_bool_true(),
            &refl,
            &refl,
        ],
    )
}

/// `kronArgs? l r`: the arguments `K` and `B` of the Kronecker certificates (`Expr.eq_of_kron`)
/// for `l` and `r`, if the values at the point stay below about a million bits.
pub fn kron_args_q(l: &RingExpr, r: &RingExpr) -> Option<(Nat, Nat)> {
    let b = packed_base(l, r);
    kron_exponent_q(
        &expr_majorant(l).add(&expr_majorant(r)),
        &nat_max(expr_max_code(&b, l), expr_max_code(&b, r)),
        &kron_max_bits(),
    )
    .map(|k| (k, b))
}

/// `kronArgs₂? l₁ r₁ l₂ r₂`: the arguments `K` and `B` shared by the Kronecker certificates for
/// `l₁ = r₁` and `l₂ = r₂`.
pub fn kron_args2_q(
    l1: &RingExpr,
    r1: &RingExpr,
    l2: &RingExpr,
    r2: &RingExpr,
) -> Option<(Nat, Nat)> {
    let b = nat_max(packed_base(l1, r1), packed_base(l2, r2));
    let norm = nat_max(
        expr_majorant(l1).add(&expr_majorant(r1)),
        expr_majorant(l2).add(&expr_majorant(r2)),
    );
    let max_code = nat_max(
        nat_max(expr_max_code(&b, l1), expr_max_code(&b, r1)),
        nat_max(expr_max_code(&b, l2), expr_max_code(&b, r2)),
    );
    kron_exponent_q(&norm, &max_code, &kron_max_bits()).map(|k| (k, b))
}

/// `kronLinExponent₂? l₁ r₁ l₂ r₂`: the exponent `K` shared by the linear Kronecker certificates
/// for `l₁ = r₁` and `l₂ = r₂`.
pub fn kron_lin_exponent2_q(
    l1: &RingExpr,
    r1: &RingExpr,
    l2: &RingExpr,
    r2: &RingExpr,
) -> Option<Nat> {
    let k1 = kron_lin_exponent_q(l1, r1, &kron_max_bits())?;
    let k2 = kron_lin_exponent_q(l2, r2, &kron_max_bits())?;
    let k = nat_max(k1, k2);
    let max_code = nat_max(
        nat_max(expr_lin_code(l1), expr_lin_code(r1)),
        nat_max(expr_lin_code(l2), expr_lin_code(r2)),
    );
    if k.mul(&max_code.add(&Nat::small(1))) > kron_max_bits() {
        None
    } else {
        Some(k)
    }
}

/// `mkKronLinProof h l r K`: `h` applied to the arguments `K l r hl hK h` of the linear Kronecker
/// certificates (`Expr.eq_of_kronLin`).
pub fn mk_kron_lin_proof(h: Expr, l: &RingExpr, r: &RingExpr, k: &Nat) -> Expr {
    let ev = app(
        cl(KRON_LIN_EVAL_K.get(), &[]),
        &[&mk_raw_nat_lit(k.clone()), &re_expr(l)],
    );
    app(
        h,
        &[
            &mk_raw_nat_lit(k.clone()),
            &re_expr(l),
            &re_expr(r),
            &eager_refl_bool_true(),
            &eager_refl_bool_true(),
            &refl_int(ev),
        ],
    )
}

/// `mkApp2 (mkConst ``Grind.CommRing.Expr.kronLinEval_k) (mkRawNatLit K) (toExpr e)`.
pub fn kron_lin_eval(k: &Nat, e: &RingExpr) -> Expr {
    app(
        cl(KRON_LIN_EVAL_K.get(), &[]),
        &[&mk_raw_nat_lit(k.clone()), &re_expr(e)],
    )
}

/// `mkApp3 (mkConst ``Grind.CommRing.Expr.kronEval_k) (mkRawNatLit K) (mkRawNatLit B) (toExpr e)`.
pub fn kron_eval(k: &Nat, b: &Nat, e: &RingExpr) -> Expr {
    app(
        cl(KRON_EVAL_K.get(), &[]),
        &[
            &mk_raw_nat_lit(k.clone()),
            &mk_raw_nat_lit(b.clone()),
            &re_expr(e),
        ],
    )
}

/// `mkKronProof h l r K B`: `h` applied to the arguments `K B l r hB hK h` of the Kronecker
/// certificates (`Expr.eq_of_kron`).
pub fn mk_kron_proof(h: Expr, l: &RingExpr, r: &RingExpr, k: &Nat, b: &Nat) -> Expr {
    app(
        h,
        &[
            &mk_raw_nat_lit(k.clone()),
            &mk_raw_nat_lit(b.clone()),
            &re_expr(l),
            &re_expr(r),
            &eager_refl_bool_true(),
            &eager_refl_bool_true(),
            &refl_int(kron_eval(k, b, l)),
        ],
    )
}

/// `usePacked size`: the packed certificates pay off for a polynomial with `size` monomials.
pub fn use_packed(size: u64) -> bool {
    size >= 8
}

/// `semiOk B l r`: `l` and `r` pass the checks of the semiring certificates in base `B`
/// (`Expr.degSOk_k`).
pub fn semi_ok(b: &Nat, l: &RingExpr, r: &RingExpr) -> bool {
    Nat::small(1) < *b && expr_deg_s(b, l) < *b && expr_deg_s(b, r) < *b
}

/// `linSemiOk l r`: `l` and `r` pass the checks of the linear semiring certificates
/// (`Expr.linSOk_k`).
pub fn lin_semi_ok(l: &RingExpr, r: &RingExpr) -> bool {
    expr_lin_s(l) <= Nat::small(1) && expr_lin_s(r) <= Nat::small(1)
}

/// A monomial as a key of the stepwise certificates' memo: Lean's `Hashable Mon` and `BEq Mon`.
struct MonKey(Mon);

impl PartialEq for MonKey {
    fn eq(&self, other: &Self) -> bool {
        use slean_rt::containers::key::Key as _;
        self.0.key_eq(&other.0)
    }
}

impl Eq for MonKey {}

impl std::hash::Hash for MonKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        use slean_rt::containers::key::Key as _;
        state.write_u64(self.0.key_hash());
    }
}

/// `StepM`'s state: the memoized `toExpr` of the monomials of the stepwise certificates, which
/// repeat each other (`StateM (Std.HashMap Mon Expr)`).
#[derive(Default)]
pub struct StepMemo(HashMap<MonKey, Expr>);

impl StepMemo {
    /// `monE m`.
    fn mon_e(&mut self, m: &Mon) -> Expr {
        self.0
            .entry(MonKey(m.clone()))
            .or_insert_with(|| of_mon(m.clone()))
            .clone()
    }

    /// `polyE p`.
    pub fn poly_e(&mut self, p: &Poly) -> Expr {
        let mut terms = Vec::new();
        let mut p = p;
        let last = loop {
            match p.view() {
                PolyView::Num { k } => break app(cl(POLY_NUM.get(), &[]), &[&mk_int_lit_k(k)]),
                PolyView::Add { k, v: m, p: rest } => {
                    terms.push((mk_int_lit_k(k), self.mon_e(m)));
                    p = rest;
                }
            }
        };
        terms.into_iter().rev().fold(last, |acc, (k, m)| {
            app(cl(POLY_ADD.get(), &[]), &[&k, &m, &acc])
        })
    }

    /// `polyListE ps`.
    fn poly_list_e(&mut self, ps: &[Poly]) -> Expr {
        let zero = Level::zero();
        let poly_t = cl(POLY.get(), &[]);
        let mut acc = app(cl(LIST_NIL.get(), &[&zero]), &[&poly_t]);
        for p in ps.iter().rev() {
            let p_e = self.poly_e(p);
            acc = app(cl(LIST_CONS.get(), &[&zero]), &[&poly_t, &p_e, &acc]);
        }
        acc
    }
}

/// `StepMode`: the structures of the stepwise certificates, commutative rings of characteristic
/// zero, commutative semirings, and commutative rings of characteristic `c`.
#[derive(Clone)]
pub enum StepMode {
    Ring,
    Semiring,
    Char(Nat, Expr),
}

/// `mulTermsC p₁ p₂ c`: the partial products of `p₁ * p₂` in characteristic `c`, as
/// `Poly.mulTermsC_k`.
fn mul_terms_c(p1: &Poly, p2: &Poly, c: &Nat) -> Vec<Poly> {
    let mut out = Vec::new();
    let mut p1 = p1;
    loop {
        match p1.view() {
            PolyView::Num { k } => {
                out.push(cs::mul_const_c(k, p2.clone(), c.clone()));
                return out;
            }
            PolyView::Add { k, v: m, p: rest } => {
                out.push(cs::mul_mon_c(k, m.clone(), p2.clone(), c.clone()));
                p1 = rest;
            }
        }
    }
}

impl StepMode {
    /// `leafPoly e`: the polynomial of a subterm without large products.
    pub fn leaf_poly(&self, e: &RingExpr) -> Poly {
        match self {
            StepMode::Ring => cs::to_poly(e.clone()),
            StepMode::Semiring => {
                slean_init::tactics::init::grind::ring::comm_semiring_adapter::to_poly_s(e.clone())
            }
            StepMode::Char(c, _) => cs::expr_to_poly_c(e.clone(), c.clone()),
        }
    }

    fn mul(&self, p1: &Poly, p2: &Poly) -> Poly {
        match self {
            StepMode::Char(c, _) => cs::poly_mul_c(p1.clone(), p2.clone(), c.clone()),
            _ => cs::poly_mul(p1.clone(), p2.clone()),
        }
    }

    fn terms(&self, p1: &Poly, p2: &Poly) -> Vec<Poly> {
        match self {
            StepMode::Char(c, _) => mul_terms_c(p1, p2, c),
            _ => mul_terms(p1, p2),
        }
    }

    fn add(&self, p1: &Poly, p2: &Poly) -> Poly {
        match self {
            StepMode::Char(c, _) => cs::combine_c(p1.clone(), p2.clone(), c.clone()),
            _ => cs::combine(p1.clone(), p2.clone()),
        }
    }

    fn neg(&self, p: &Poly) -> Poly {
        match self {
            StepMode::Char(c, _) => cs::mul_const_c(&Int::from_i64(-1), p.clone(), c.clone()),
            _ => cs::mul_const(&Int::from_i64(-1), p.clone()),
        }
    }

    /// `thm u type inst ctx ring semiring char`: the theorem of the mode applied to the carrier,
    /// its instances and `ctx`.
    fn thm(&self, s: &StepCtx<'_>, ring: &Name, semiring: &Name, char: &Name) -> Expr {
        match self {
            StepMode::Ring => app(cl(ring, &[s.u]), &[s.ty, s.inst, s.ctx]),
            StepMode::Semiring => app(cl(semiring, &[s.u]), &[s.ty, s.inst, s.ctx]),
            StepMode::Char(c, char_inst) => app(
                cl(char, &[s.u]),
                &[
                    s.ty,
                    &crate::data::vocab::expr::mk_nat_lit(c.clone()),
                    s.inst,
                    char_inst,
                    s.ctx,
                ],
            ),
        }
    }
}

/// The fixed arguments of `denoteSteps?`: `type inst ctx u mode`.
pub struct StepCtx<'x> {
    pub ty: &'x Expr,
    pub inst: &'x Expr,
    pub ctx: &'x Expr,
    pub u: &'x Level,
    pub mode: &'x StepMode,
}

/// `Eq.refl` of the list of partial products `tsE`.
fn refl_list(ts_e: &Expr) -> Expr {
    let list_poly = app(cl(LIST.get(), &[&Level::zero()]), &[&cl(POLY.get(), &[])]);
    app(cl(EQ_REFL.get(), &[&level_one()]), &[&list_poly, ts_e])
}

/// `denoteSteps?.proof e r`: the expression of the polynomial of `e` and the proof, stepwise (`r`)
/// or with `Expr.toPolyX_k` (or its versions).
pub fn denote_steps_proof(
    s: &StepCtx<'_>,
    memo: &mut StepMemo,
    e: &RingExpr,
    r: Option<(Poly, Expr, Expr)>,
) -> (Expr, Expr) {
    match r {
        Some((_, p_e, h)) => (p_e, h),
        None => {
            let p = s.mode.leaf_poly(e);
            let p_e = memo.poly_e(&p);
            let thm = s.mode.thm(
                s,
                DENOTE_EQ_OF_TO_POLY_X.get(),
                DENOTE_S_EQ_OF_TO_POLY_SX.get(),
                DENOTE_EQ_OF_TO_POLY_XC.get(),
            );
            let h = app(
                thm,
                &[
                    &bool_expr(use_balanced(e, len(&p))),
                    &re_expr(e),
                    &p_e,
                    &refl_poly(&p_e),
                ],
            );
            (p_e, h)
        }
    }
}

/// `denoteSteps? type inst ctx u mode e`: for `e` with a large product, the polynomial `p` of `e`,
/// its expression, and a proof of `e.denote ctx = p.denote ctx` that states the polynomial and the
/// partial products of each large product; subterms without a large product are checked with
/// `Expr.toPolyX_k` (`Expr.toPolySX_k`, `Expr.toPolyXC_k`).
pub fn denote_steps_q(
    s: &StepCtx<'_>,
    memo: &mut StepMemo,
    e: &RingExpr,
) -> Option<(Poly, Expr, Expr)> {
    let mode = s.mode;
    match e.view() {
        ExprView::Mul { a, b } => {
            let ra = denote_steps_q(s, memo, a);
            let rb = denote_steps_q(s, memo, b);
            let pa = ra
                .as_ref()
                .map_or_else(|| mode.leaf_poly(a), |r| r.0.clone());
            let pb = rb
                .as_ref()
                .map_or_else(|| mode.leaf_poly(b), |r| r.0.clone());
            if !(ra.is_some() || rb.is_some() || is_large_product(len(&pa), len(&pb))) {
                return None;
            }
            let (pa_e, ha) = denote_steps_proof(s, memo, a, ra);
            let (pb_e, hb) = denote_steps_proof(s, memo, b, rb);
            let ts_e = memo.poly_list_e(&mode.terms(&pa, &pb));
            let p = mode.mul(&pa, &pb);
            let p_e = memo.poly_e(&p);
            let thm = mode.thm(
                s,
                DENOTE_MUL_OF_TERMS.get(),
                DENOTE_S_MUL_OF_TERMS.get(),
                DENOTE_MUL_OF_TERMS_C.get(),
            );
            let h = app(
                thm,
                &[
                    &re_expr(a),
                    &re_expr(b),
                    &pa_e,
                    &pb_e,
                    &ts_e,
                    &p_e,
                    &ha,
                    &hb,
                    &refl_list(&ts_e),
                    &refl_poly(&p_e),
                ],
            );
            Some((p, p_e, h))
        }
        ExprView::Pow { a, k } => {
            let ra = denote_steps_q(s, memo, a);
            let pa = ra
                .as_ref()
                .map_or_else(|| mode.leaf_poly(a), |r| r.0.clone());
            let la = len(&pa);
            if !(*k >= Nat::small(2)
                && (ra.is_some() || is_large_product(la, la.saturating_mul(sat_u64(k)))))
            {
                return None;
            }
            let (pa_e, ha) = denote_steps_proof(s, memo, a, ra);
            let a_e = re_expr(a);
            let mut q = pa.clone();
            let mut q_e = pa_e.clone();
            // `a ^ 1 = a` is the same statement in every mode up to the denotation.
            let one = if matches!(mode, StepMode::Semiring) {
                DENOTE_S_POW_ONE_OF.get()
            } else {
                DENOTE_POW_ONE_OF.get()
            };
            let mut hq = app(cl(one, &[s.u]), &[s.ty, s.inst, s.ctx, &a_e, &pa_e, &ha]);
            let reps = sat_u64(k);
            for j in 1..reps {
                let ts_e = memo.poly_list_e(&mode.terms(&pa, &q));
                let p = mode.mul(&pa, &q);
                let p_e = memo.poly_e(&p);
                let thm = mode.thm(
                    s,
                    DENOTE_POW_SUCC_OF_TERMS.get(),
                    DENOTE_S_POW_SUCC_OF_TERMS.get(),
                    DENOTE_POW_SUCC_OF_TERMS_C.get(),
                );
                hq = app(
                    thm,
                    &[
                        &a_e,
                        &mk_raw_nat_lit(Nat::from_u64(j)),
                        &pa_e,
                        &q_e,
                        &ts_e,
                        &p_e,
                        &ha,
                        &hq,
                        &refl_list(&ts_e),
                        &refl_poly(&p_e),
                    ],
                );
                q = p;
                q_e = p_e;
            }
            Some((q, q_e, hq))
        }
        ExprView::Add { a, b } | ExprView::Sub { a, b } => {
            let is_add = matches!(e.view(), ExprView::Add { .. });
            if matches!(mode, StepMode::Semiring) && !is_add {
                return None;
            }
            let ra = denote_steps_q(s, memo, a);
            let rb = denote_steps_q(s, memo, b);
            if ra.is_none() && rb.is_none() {
                return None;
            }
            let pa = ra
                .as_ref()
                .map_or_else(|| mode.leaf_poly(a), |r| r.0.clone());
            let pb = rb
                .as_ref()
                .map_or_else(|| mode.leaf_poly(b), |r| r.0.clone());
            let (pa_e, ha) = denote_steps_proof(s, memo, a, ra);
            let (pb_e, hb) = denote_steps_proof(s, memo, b, rb);
            let (name, p) = if is_add {
                (
                    mode.thm(
                        s,
                        DENOTE_ADD_OF.get(),
                        DENOTE_S_ADD_OF.get(),
                        DENOTE_ADD_OF_C.get(),
                    ),
                    mode.add(&pa, &pb),
                )
            } else {
                (
                    mode.thm(
                        s,
                        DENOTE_SUB_OF.get(),
                        &Name::anonymous(),
                        DENOTE_SUB_OF_C.get(),
                    ),
                    mode.add(&pa, &mode.neg(&pb)),
                )
            };
            let p_e = memo.poly_e(&p);
            let h = app(
                name,
                &[
                    &re_expr(a),
                    &re_expr(b),
                    &pa_e,
                    &pb_e,
                    &p_e,
                    &ha,
                    &hb,
                    &refl_poly(&p_e),
                ],
            );
            Some((p, p_e, h))
        }
        ExprView::Neg { a } => {
            if matches!(mode, StepMode::Semiring) {
                return None;
            }
            let (pa, pa_e, ha) = denote_steps_q(s, memo, a)?;
            let p = mode.neg(&pa);
            let p_e = memo.poly_e(&p);
            let thm = mode.thm(
                s,
                DENOTE_NEG_OF.get(),
                &Name::anonymous(),
                DENOTE_NEG_OF_C.get(),
            );
            let h = app(thm, &[&re_expr(a), &pa_e, &p_e, &ha, &refl_poly(&p_e)]);
            Some((p, p_e, h))
        }
        _ => None,
    }
}

/// `(denoteSteps? type inst ctx u mode e).run' {}`.
pub fn denote_steps_run(s: &StepCtx<'_>, e: &RingExpr) -> Option<(Poly, Expr, Expr)> {
    denote_steps_q(s, &mut StepMemo::default(), e)
}

/// `denoteStepsBoth? type inst ctx u mode l r`: the expressions of the polynomials of `l` and `r`
/// and the proofs of `l.denote ctx = pl.denote ctx` and `r.denote ctx = pr.denote ctx` with
/// `denoteSteps?`, if `l` or `r` has a large product.
pub fn denote_steps_both_q(
    s: &StepCtx<'_>,
    l: &RingExpr,
    r: &RingExpr,
) -> Option<((Expr, Expr), (Expr, Expr))> {
    let mut memo = StepMemo::default();
    let r1 = denote_steps_q(s, &mut memo, l);
    let r2 = denote_steps_q(s, &mut memo, r);
    if r1.is_none() && r2.is_none() {
        return None;
    }
    let a = denote_steps_proof(s, &mut memo, l, r1);
    let b = denote_steps_proof(s, &mut memo, r, r2);
    Some((a, b))
}

/// `denoteStepsPair? type inst ctx u mode l r`: the proofs of `l.denote ctx = p.denote ctx` and
/// `r.denote ctx = p.denote ctx` with `denoteSteps?`, and the expression of `p`, if `l` or `r` has
/// a large product.
pub fn denote_steps_pair_q(
    s: &StepCtx<'_>,
    l: &RingExpr,
    r: &RingExpr,
) -> Option<(Expr, Expr, Expr)> {
    let mut memo = StepMemo::default();
    let r1 = denote_steps_q(s, &mut memo, l);
    let r2 = denote_steps_q(s, &mut memo, r);
    if r1.is_none() && r2.is_none() {
        return None;
    }
    let (p_e, h1) = denote_steps_proof(s, &mut memo, l, r1);
    let (_, h2) = denote_steps_proof(s, &mut memo, r, r2);
    Some((p_e, h1, h2))
}

/// An `Int.Internal.Linear.Expr`: a linear `Int` expression (`toLinearExpr?`'s result).
pub enum LinExpr {
    Num(Int),
    Var(Nat),
    Add(Box<LinExpr>, Box<LinExpr>),
    Sub(Box<LinExpr>, Box<LinExpr>),
    Neg(Box<LinExpr>),
    MulL(Int, Box<LinExpr>),
    MulR(Box<LinExpr>, Int),
}

/// `toLinearExpr? e`: `e` as a linear `Int` expression, of numerals, variables, `+`, `-`,
/// negation and products with a numeral.
pub fn to_linear_expr_q(e: &RingExpr) -> Option<LinExpr> {
    Some(match e.view() {
        ExprView::Num { k } => LinExpr::Num(k.clone()),
        ExprView::Var { i } => LinExpr::Var(i.clone()),
        ExprView::Add { a, b } => LinExpr::Add(
            Box::new(to_linear_expr_q(a)?),
            Box::new(to_linear_expr_q(b)?),
        ),
        ExprView::Sub { a, b } => LinExpr::Sub(
            Box::new(to_linear_expr_q(a)?),
            Box::new(to_linear_expr_q(b)?),
        ),
        ExprView::Neg { a } => LinExpr::Neg(Box::new(to_linear_expr_q(a)?)),
        ExprView::Mul { a, b } => match (a.view(), b.view()) {
            (ExprView::Num { k }, _) => LinExpr::MulL(k.clone(), Box::new(to_linear_expr_q(b)?)),
            (_, ExprView::Num { k }) => LinExpr::MulR(Box::new(to_linear_expr_q(a)?), k.clone()),
            _ => return None,
        },
        _ => return None,
    })
}

/// `ofLinearExpr e`: `e` as an expression, its numerals `OfNat.ofNat` and `Neg.neg` applications,
/// as `Int.Internal.Linear.Expr.denote_k` produces them in the terms the certificate is matched
/// against.
pub fn of_linear_expr(e: &LinExpr) -> Expr {
    let c = |n: &Name| cl(n, &[]);
    match e {
        LinExpr::Num(v) => app(c(LIN_NUM.get()), &[&int_to_expr(v)]),
        LinExpr::Var(i) => app(c(LIN_VAR.get()), &[&mk_raw_nat_lit(i.clone())]),
        LinExpr::Neg(a) => app(c(LIN_NEG.get()), &[&of_linear_expr(a)]),
        LinExpr::Add(a, b) => app(c(LIN_ADD.get()), &[&of_linear_expr(a), &of_linear_expr(b)]),
        LinExpr::Sub(a, b) => app(c(LIN_SUB.get()), &[&of_linear_expr(a), &of_linear_expr(b)]),
        LinExpr::MulL(k, a) => app(c(LIN_MUL_L.get()), &[&int_to_expr(k), &of_linear_expr(a)]),
        LinExpr::MulR(a, k) => app(c(LIN_MUL_R.get()), &[&of_linear_expr(a), &int_to_expr(k)]),
    }
}
