//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/Kronecker.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), in part: the parameters of the certificates by Kronecker
//! substitution (`Init/Grind/Ring/Kronecker.lean`) that grind's ring solver states
//! (`Grind/Arith/CommRing/Proof.lean`). Ported: `kronSatBits`, `satMul`, `satPow`, `exprDegB`,
//! `exprExpandsSum` (with its `isSum`), `exprMajorant`, `polyMaxDeg`, `polyNorm1`, `monCode`,
//! `polyMaxCode`, `exprMaxCode` and `kronExponent?`. Not yet: the parameters of the linear and
//! field certificates (`exprLin`, `exprLinS`, `exprDegS`, `exprLinCode`, `kronLinExponent?`,
//! `invLookup`, `exprMajQ`, `kronQArgs?`, `exprDegQL`, `kronQLinExponent?`), and the C entries.
//!
//! Safe code over lean-types handles.

use lean_obj::{LeanLazy, Nat};
use lean_types::init::grind::ring::comm_solver::{Expr, ExprView, Mon, MonView, Poly, PolyView};
use lean_types::prelude::*;
use slean_init::tactics::init::grind::ring::comm_solver as cs;

/// `kronSatBits`: the estimates saturate at `2 ^ kronSatBits`, larger than the bit limit of every
/// Kronecker certificate, so an estimate that reaches it rejects the certificate
/// (`kronExponent?`) and is never computed in full.
const KRON_SAT_BITS: u64 = 1 << 22;

/// `2 ^ kronSatBits`, a closed term: built once.
static SATURATED: LeanLazy<Nat> =
    LeanLazy::new(|| Nat::small(2).pow(&Nat::from_u64(KRON_SAT_BITS)));

fn sat_bits() -> Nat {
    Nat::from_u64(KRON_SAT_BITS)
}

fn log2(a: &Nat) -> Nat {
    slean_rt::nat::log2(a)
}

fn max(a: Nat, b: Nat) -> Nat {
    if a <= b { b } else { a }
}

/// `satMul a b`: `a * b`, or a value of at least `2 ^ kronSatBits` if `a * b` is larger.
pub fn sat_mul(a: &Nat, b: &Nat) -> Nat {
    if log2(a).add(&log2(b)) < sat_bits() {
        a.mul(b)
    } else {
        SATURATED.get().clone()
    }
}

/// `satPow a k`: `a ^ k`, or a value of at least `2 ^ kronSatBits` if `a ^ k` is larger. A
/// saturated `a` stays saturated even for `k = 0`.
pub fn sat_pow(a: &Nat, k: &Nat) -> Nat {
    let la = log2(a);
    if sat_bits() <= la {
        a.clone()
    } else if *a <= Nat::small(1) || k.mul(&la) < sat_bits() {
        a.pow(k)
    } else {
        SATURATED.get().clone()
    }
}

/// `exprDegB e`: the degree bound `Grind.CommRing.Expr.degB_k` of `e`.
pub fn expr_deg_b(e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => Nat::small(0),
        ExprView::Var { .. } => Nat::small(1),
        ExprView::Neg { a } => expr_deg_b(a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => max(expr_deg_b(a), expr_deg_b(b)),
        ExprView::Mul { a, b } => expr_deg_b(a).add(&expr_deg_b(b)),
        ExprView::Pow { a, k } => expr_deg_b(a).mul(k),
    }
}

/// `exprExpandsSum.isSum e`: a sum or difference of degree at least `1`.
fn is_sum(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Add { .. } | ExprView::Sub { .. })
        && expr_deg_b(e) >= Nat::small(1)
}

/// `exprExpandsSum e`: normalizing `e` multiplies out a sum (a product or power with a sum of
/// nonconstant terms). Otherwise normalizing `e` only merges terms, which is cheaper than a
/// Kronecker certificate.
pub fn expr_expands_sum(e: &Expr) -> bool {
    let one = Nat::small(1);
    match e.view() {
        ExprView::Mul { a, b } => {
            (is_sum(a) && expr_deg_b(b) >= one)
                || (is_sum(b) && expr_deg_b(a) >= one)
                || expr_expands_sum(a)
                || expr_expands_sum(b)
        }
        ExprView::Pow { a, k } => (*k >= Nat::small(2) && is_sum(a)) || expr_expands_sum(a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => {
            expr_expands_sum(a) || expr_expands_sum(b)
        }
        ExprView::Neg { a } => expr_expands_sum(a),
        _ => false,
    }
}

/// `exprMajorant e`: the coefficient bound `Grind.CommRing.Expr.majorant_k` of `e`.
pub fn expr_majorant(e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { k } | ExprView::IntCast { k } => k.nat_abs(),
        ExprView::NatCast { k } => k.clone(),
        ExprView::Var { .. } => Nat::small(1),
        ExprView::Neg { a } => expr_majorant(a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => expr_majorant(a).add(&expr_majorant(b)),
        ExprView::Mul { a, b } => sat_mul(&expr_majorant(a), &expr_majorant(b)),
        ExprView::Pow { a, k } => sat_pow(&expr_majorant(a), k),
    }
}

/// `polyMaxDeg p`: the largest degree of the monomials of `p` (`Grind.CommRing.Poly.maxDeg_k`).
pub fn poly_max_deg(p: &Poly) -> Nat {
    let mut r = Nat::small(0);
    let mut p = p;
    while let PolyView::Add { v, p: rest, .. } = p.view() {
        r = max(r, cs::degree(v));
        p = rest;
    }
    r
}

/// `polyNorm1 p`: the sum of the absolute values of the coefficients of `p`
/// (`Grind.CommRing.Poly.norm1_k`).
pub fn poly_norm1(p: &Poly) -> Nat {
    let mut r = Nat::small(0);
    let mut p = p;
    loop {
        match p.view() {
            PolyView::Num { k } => return r.add(&k.nat_abs()),
            PolyView::Add { k, p: rest, .. } => {
                r = r.add(&k.nat_abs());
                p = rest;
            }
        }
    }
}

/// `monCode B m`: the packed code of `m` in base `B`, `Σ kᵢ * B ^ xᵢ`
/// (`Grind.CommRing.Mon.code_k`).
pub fn mon_code(b: &Nat, m: &Mon) -> Nat {
    let mut r = Nat::small(0);
    let mut m = m;
    while let MonView::Mult { p: pw, m: rest } = m.view() {
        r = r.add(&pw.k().mul(&b.pow(pw.x())));
        m = rest;
    }
    r
}

/// `polyMaxCode B p`: the largest packed code of the monomials of `p`.
pub fn poly_max_code(b: &Nat, p: &Poly) -> Nat {
    let mut r = Nat::small(0);
    let mut p = p;
    while let PolyView::Add { v, p: rest, .. } = p.view() {
        r = max(r, mon_code(b, v));
        p = rest;
    }
    r
}

/// `exprMaxCode B e`: an upper bound on the packed codes of the monomials of the polynomials of
/// `e` and its subterms. The base of `a ^ 0` counts too, since the kernel evaluates it at the
/// point.
pub fn expr_max_code(b: &Nat, e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => Nat::small(0),
        ExprView::Var { i } => sat_pow(b, i),
        ExprView::Neg { a } => expr_max_code(b, a),
        ExprView::Add { a, b: c } | ExprView::Sub { a, b: c } => {
            max(expr_max_code(b, a), expr_max_code(b, c))
        }
        ExprView::Mul { a, b: c } => expr_max_code(b, a).add(&expr_max_code(b, c)),
        ExprView::Pow { a, k } => {
            let c = expr_max_code(b, a);
            if k.is_zero() { c } else { sat_mul(&c, k) }
        }
    }
}

/// `kronExponent? norm maxCode maxBits`: the exponent `K` of a Kronecker certificate whose
/// coefficients are bounded by `norm` and whose monomials have codes at most `maxCode`, if the
/// values at the point (about `K * maxCode` bits) stay below `maxBits` bits.
pub fn kron_exponent_q(norm: &Nat, max_code: &Nat, max_bits: &Nat) -> Option<Nat> {
    if max_code > max_bits {
        return None;
    }
    let k = log2(&Nat::small(2).mul(norm)).add(&Nat::small(1));
    if k.mul(&max_code.add(&Nat::small(1))) > *max_bits {
        None
    } else {
        Some(k)
    }
}
