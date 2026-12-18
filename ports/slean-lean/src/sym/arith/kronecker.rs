//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/Kronecker.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the parameters of the certificates by Kronecker substitution
//! (`Init/Grind/Ring/Kronecker.lean`), the elaborator side of the bounds that the kernel checks,
//! for grind's ring solver (`Grind/Arith/CommRing/Proof.lean`) and the `Sym.Arith` normalizer
//! (`Sym/Arith/Norm.lean`). Not yet: the C entries.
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

/// `exprLin e`: `Grind.CommRing.Expr.lin_k e`, `exprDegB` with `|||` in place of the maximum.
pub fn expr_lin(e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => Nat::small(0),
        ExprView::Var { .. } => Nat::small(1),
        ExprView::Neg { a } => expr_lin(a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => expr_lin(a).lor(&expr_lin(b)),
        ExprView::Mul { a, b } => expr_lin(a).add(&expr_lin(b)),
        ExprView::Pow { a, k } => expr_lin(a).mul(k),
    }
}

/// `exprLinS e`: `Grind.CommRing.Expr.linS_k e`, `exprLin e`, or at least `2` if `e` is not a
/// semiring term.
pub fn expr_lin_s(e: &Expr) -> Nat {
    let two = || Nat::small(2);
    match e.view() {
        ExprView::Num { k } => {
            if *k >= lean_obj::Int::from_i64(0) {
                Nat::small(0)
            } else {
                two()
            }
        }
        ExprView::NatCast { .. } => Nat::small(0),
        ExprView::Var { .. } => Nat::small(1),
        ExprView::IntCast { .. } | ExprView::Neg { .. } | ExprView::Sub { .. } => two(),
        ExprView::Add { a, b } => expr_lin_s(a).lor(&expr_lin_s(b)),
        ExprView::Mul { a, b } => expr_lin_s(a).add(&expr_lin_s(b)),
        ExprView::Pow { a, k } => {
            let d = expr_lin_s(a);
            if two() <= d { two() } else { d.mul(k) }
        }
    }
}

/// `exprDegS B e`: `Grind.CommRing.Expr.degS_k B e`, `exprDegB e`, or `B` if `e` is not a
/// semiring term.
pub fn expr_deg_s(b: &Nat, e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { k } => {
            if *k >= lean_obj::Int::from_i64(0) {
                Nat::small(0)
            } else {
                b.clone()
            }
        }
        ExprView::NatCast { .. } => Nat::small(0),
        ExprView::Var { .. } => Nat::small(1),
        ExprView::IntCast { .. } | ExprView::Neg { .. } | ExprView::Sub { .. } => b.clone(),
        ExprView::Add { a, b: c } => max(expr_deg_s(b, a), expr_deg_s(b, c)),
        ExprView::Mul { a, b: c } => expr_deg_s(b, a).add(&expr_deg_s(b, c)),
        ExprView::Pow { a, k } => {
            let d = expr_deg_s(b, a);
            if *b <= d { b.clone() } else { d.mul(k) }
        }
    }
}

/// `exprLinCode e`: an upper bound on the codes of the values of `e` and its subterms at the point
/// of the linear certificates, where the variable `x` has code `x + 1`
/// (`Grind.CommRing.Expr.toLin`); powers count, as in `exprMaxCode`.
pub fn expr_lin_code(e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => Nat::small(0),
        ExprView::Var { i } => i.add(&Nat::small(1)),
        ExprView::Neg { a } => expr_lin_code(a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => max(expr_lin_code(a), expr_lin_code(b)),
        ExprView::Mul { a, b } => expr_lin_code(a).add(&expr_lin_code(b)),
        ExprView::Pow { a, k } => {
            let c = expr_lin_code(a);
            if k.is_zero() { c } else { sat_mul(&c, k) }
        }
    }
}

/// `kronLinExponent? l r maxBits`: the exponent `K` of the linear Kronecker certificate
/// (`Grind.CommRing.Expr.eq_of_kronLin`) for `l` and `r`, if they are linear and the values at the
/// point stay below `maxBits` bits.
pub fn kron_lin_exponent_q(l: &Expr, r: &Expr, max_bits: &Nat) -> Option<Nat> {
    let one = Nat::small(1);
    if expr_lin(l) <= one && expr_lin(r) <= one {
        kron_exponent_q(
            &expr_majorant(l).add(&expr_majorant(r)),
            &max(expr_lin_code(l), expr_lin_code(r)),
            max_bits,
        )
    } else {
        None
    }
}

/// `invLookup invs x`: `Grind.CommRing.InvVars.lookup_k`, the search stopping at the first larger
/// variable.
pub fn inv_lookup<'a>(invs: &'a [(Nat, Nat)], x: &Nat) -> Option<&'a Nat> {
    for (y, c) in invs {
        if x < y {
            return None;
        }
        if y == x {
            return Some(c);
        }
    }
    None
}

/// `exprMajQ invs e`: the coefficient bound and the denominator `Grind.CommRing.Expr.majQ_k` of
/// `e`, where the variables of `invs` denote the inverses of their numerals.
pub fn expr_maj_q(invs: &[(Nat, Nat)], e: &Expr) -> (Nat, Nat) {
    let one = || Nat::small(1);
    match e.view() {
        ExprView::Num { k } | ExprView::IntCast { k } => (k.nat_abs(), one()),
        ExprView::NatCast { k } => (k.clone(), one()),
        ExprView::Var { i } => match inv_lookup(invs, i) {
            Some(c) => (one(), c.clone()),
            None => (one(), one()),
        },
        ExprView::Neg { a } => expr_maj_q(invs, a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => {
            let (m1, d1) = expr_maj_q(invs, a);
            let (m2, d2) = expr_maj_q(invs, b);
            (sat_mul(&m1, &d2).add(&sat_mul(&m2, &d1)), sat_mul(&d1, &d2))
        }
        ExprView::Mul { a, b } => {
            let (m1, d1) = expr_maj_q(invs, a);
            let (m2, d2) = expr_maj_q(invs, b);
            (sat_mul(&m1, &m2), sat_mul(&d1, &d2))
        }
        ExprView::Pow { a, k } => {
            let (m, d) = expr_maj_q(invs, a);
            (sat_pow(&m, k), sat_pow(&d, k))
        }
    }
}

/// `kronQArgs?.go invs B e`: `exprMaxCode`, where the variables of `invs` are constants.
fn kron_q_args_go(invs: &[(Nat, Nat)], b: &Nat, e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => Nat::small(0),
        ExprView::Var { i } => {
            if inv_lookup(invs, i).is_some() {
                Nat::small(0)
            } else {
                sat_pow(b, i)
            }
        }
        ExprView::Neg { a } => kron_q_args_go(invs, b, a),
        ExprView::Add { a, b: c } | ExprView::Sub { a, b: c } => {
            max(kron_q_args_go(invs, b, a), kron_q_args_go(invs, b, c))
        }
        ExprView::Mul { a, b: c } => kron_q_args_go(invs, b, a).add(&kron_q_args_go(invs, b, c)),
        ExprView::Pow { a, k } => {
            let c = kron_q_args_go(invs, b, a);
            if k.is_zero() { c } else { sat_mul(&c, k) }
        }
    }
}

/// `kronQArgs?.deg invs e`: `exprDegB`, where the variables of `invs` are constants
/// (`Grind.CommRing.Expr.degQB_k`).
fn kron_q_args_deg(invs: &[(Nat, Nat)], e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => Nat::small(0),
        ExprView::Var { i } => {
            if inv_lookup(invs, i).is_some() {
                Nat::small(0)
            } else {
                Nat::small(1)
            }
        }
        ExprView::Neg { a } => kron_q_args_deg(invs, a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => {
            max(kron_q_args_deg(invs, a), kron_q_args_deg(invs, b))
        }
        ExprView::Mul { a, b } => kron_q_args_deg(invs, a).add(&kron_q_args_deg(invs, b)),
        ExprView::Pow { a, k } => kron_q_args_deg(invs, a).mul(k),
    }
}

/// `kronQArgs? l r invs maxBits`: the arguments `K` and `B` of the Kronecker certificate of a
/// field identity (`Grind.CommRing.Expr.eq_of_kronQ`) for `l` and `r`, if the values stay below
/// `maxBits` bits.
pub fn kron_q_args_q(
    l: &Expr,
    r: &Expr,
    invs: &[(Nat, Nat)],
    max_bits: &Nat,
) -> Option<(Nat, Nat)> {
    let b = max(
        Nat::small(2),
        max(kron_q_args_deg(invs, l), kron_q_args_deg(invs, r)).add(&Nat::small(1)),
    );
    let (ml, dl) = expr_maj_q(invs, l);
    let (mr, dr) = expr_maj_q(invs, r);
    kron_exponent_q(
        &sat_mul(&dr, &ml).add(&sat_mul(&dl, &mr)),
        &max(kron_q_args_go(invs, &b, l), kron_q_args_go(invs, &b, r)),
        max_bits,
    )
    .map(|k| (k, b))
}

/// `exprDegQL invs e`: `Grind.CommRing.Expr.degQL_k`, `exprLin` where the variables of `invs` are
/// constants.
pub fn expr_deg_ql(invs: &[(Nat, Nat)], e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => Nat::small(0),
        ExprView::Var { i } => {
            if inv_lookup(invs, i).is_some() {
                Nat::small(0)
            } else {
                Nat::small(1)
            }
        }
        ExprView::Neg { a } => expr_deg_ql(invs, a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => {
            expr_deg_ql(invs, a).lor(&expr_deg_ql(invs, b))
        }
        ExprView::Mul { a, b } => expr_deg_ql(invs, a).add(&expr_deg_ql(invs, b)),
        ExprView::Pow { a, k } => expr_deg_ql(invs, a).mul(k),
    }
}

/// `kronQLinExponent?.maxVar invs e`: `exprLinCode`, where the variables of `invs` are constants.
fn kron_q_lin_max_var(invs: &[(Nat, Nat)], e: &Expr) -> Nat {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => Nat::small(0),
        ExprView::Var { i } => {
            if inv_lookup(invs, i).is_some() {
                Nat::small(0)
            } else {
                i.add(&Nat::small(1))
            }
        }
        ExprView::Neg { a } => kron_q_lin_max_var(invs, a),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => {
            max(kron_q_lin_max_var(invs, a), kron_q_lin_max_var(invs, b))
        }
        ExprView::Mul { a, b } => kron_q_lin_max_var(invs, a).add(&kron_q_lin_max_var(invs, b)),
        ExprView::Pow { a, k } => {
            let c = kron_q_lin_max_var(invs, a);
            if k.is_zero() { c } else { sat_mul(&c, k) }
        }
    }
}

/// `kronQLinExponent? l r invs maxBits`: the exponent `K` of the linear field certificate
/// (`Grind.CommRing.Expr.eq_of_kronQLin`) for `l` and `r`, if they are linear in the variables not
/// in `invs` and the values stay below `maxBits` bits.
pub fn kron_q_lin_exponent_q(
    l: &Expr,
    r: &Expr,
    invs: &[(Nat, Nat)],
    max_bits: &Nat,
) -> Option<Nat> {
    let one = Nat::small(1);
    if expr_deg_ql(invs, l) <= one && expr_deg_ql(invs, r) <= one {
        let (ml, dl) = expr_maj_q(invs, l);
        let (mr, dr) = expr_maj_q(invs, r);
        kron_exponent_q(
            &sat_mul(&dr, &ml).add(&sat_mul(&dl, &mr)),
            &max(kron_q_lin_max_var(invs, l), kron_q_lin_max_var(invs, r)),
            max_bits,
        )
    } else {
        None
    }
}

/// This module's computed constants (spec 016): without them the module is left out of the
/// module-initializer table.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Arith.kronSatBits", module = "Lean.Meta.Sym.Arith.Kronecker")] pub c_l_lean_meta_sym_arith_kronsatbits "Lean.Meta.Sym.Arith.kronSatBits" = { boxed(super::KRON_SAT_BITS as usize) } }
}
