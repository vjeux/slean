//! Port of Lean v4.37.0's `src/Init/Grind/Ordered/Linarith.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the `linarith` module of `grind`, linear combinations of variables in
//! normal form (variables in decreasing order, no zero coefficient) and their arithmetic.

use lean_obj::{Int, Nat};
use lean_types::init::grind::ordered::linarith::{Expr, ExprView, Poly, PolyApi as _, PolyView};

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

/// The terms of `p`.
fn terms(p: &Poly) -> Vec<(Int, Nat)> {
    let mut ts = Vec::new();
    let mut cur = p.clone();
    while let PolyView::Add { k, v, p } = cur.view() {
        ts.push((k.clone(), v.clone()));
        let next = p.clone();
        cur = next;
    }
    ts
}

/// `p`'s terms in front of `tail`.
fn prepend(ts: Vec<(Int, Nat)>, tail: Poly) -> Poly {
    ts.into_iter()
        .rev()
        .fold(tail, |acc, (k, v)| Poly::add(k, v, acc))
}

/// `Poly.coeff p x`: the coefficient of `x` (its first term), `0` if there is none.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.coeff", boxed)]
pub fn coeff(p: &Poly, x: &Nat) -> Int {
    let mut cur = p.clone();
    while let PolyView::Add { k, v, p } = cur.view() {
        if v == x {
            return k.clone();
        }
        let next = p.clone();
        cur = next;
    }
    int(0)
}

/// `Poly.insert k v p`: `k * v` added to `p` before the first variable less than `v` (merged
/// with an equal one, dropped when the sum is zero).
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.insert")]
pub fn insert(k: Int, v: Nat, p: Poly) -> Poly {
    let ts = terms(&p);
    let mut out: Vec<(Int, Nat)> = Vec::with_capacity(ts.len() + 1);
    let mut it = ts.into_iter();
    while let Some((k2, v2)) = it.next() {
        if v2 < v {
            out.push((k, v));
            out.push((k2, v2));
            out.extend(it);
            return prepend(out, Poly::nil());
        } else if v == v2 {
            let s = k.add(&k2);
            if s != int(0) {
                out.push((s, v2));
            }
            out.extend(it);
            return prepend(out, Poly::nil());
        }
        out.push((k2, v2));
    }
    out.push((k, v));
    prepend(out, Poly::nil())
}

/// `Poly.norm p`: the terms of `p` inserted one by one, from the last.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.norm")]
pub fn norm(p: Poly) -> Poly {
    terms(&p)
        .into_iter()
        .rev()
        .fold(Poly::nil(), |acc, (k, v)| insert(k, v, acc))
}

/// `Poly.append p₁ p₂`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.append", boxed)]
pub fn append(p1: Poly, p2: &Poly) -> Poly {
    prepend(terms(&p1), p2.clone())
}

/// `Poly.combine p₁ p₂`: the sum of two normalized combinations.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.combine")]
pub fn combine(p1: Poly, p2: Poly) -> Poly {
    let mut out: Vec<(Int, Nat)> = Vec::new();
    let (mut p1, mut p2) = (p1, p2);
    let tail = loop {
        match (p1.view(), p2.view()) {
            (PolyView::Nil, _) => break p2,
            (_, PolyView::Nil) => break p1,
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
                    if a != int(0) {
                        out.push((a, x1.clone()));
                    }
                    let (r1, r2) = (r1.clone(), r2.clone());
                    p1 = r1;
                    p2 = r2;
                } else if x2 < x1 {
                    out.push((a1.clone(), x1.clone()));
                    let r1 = r1.clone();
                    p1 = r1;
                } else {
                    out.push((a2.clone(), x2.clone()));
                    let r2 = r2.clone();
                    p2 = r2;
                }
            }
        }
    };
    prepend(out, tail)
}

/// `Expr.toPoly'.go coeff e p`: the terms of `coeff * e`, left to right, in front of `p`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Expr.toPoly'.go")]
pub fn to_poly_prime_go(coeff: Int, e: Expr, p: Poly) -> Poly {
    go(&coeff, &e, p)
}

fn go(coeff: &Int, e: &Expr, p: Poly) -> Poly {
    match e.view() {
        ExprView::Zero => p,
        ExprView::Var { i } => Poly::add(coeff.clone(), i.clone(), p),
        ExprView::Add { a, b } => go(coeff, a, go(coeff, b, p)),
        ExprView::Sub { a, b } => go(coeff, a, go(&coeff.neg(), b, p)),
        ExprView::NatMul { k, a } => {
            if k.is_zero() {
                p
            } else {
                go(&coeff.mul(&k.to_int()), a, p)
            }
        }
        ExprView::IntMul { k, a } => {
            if *k == int(0) {
                p
            } else {
                go(&coeff.mul(k), a, p)
            }
        }
        ExprView::Neg { a } => go(&coeff.neg(), a, p),
    }
}

/// `Expr.toPoly' e`: `go 1 e .nil`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Expr.toPoly'")]
pub fn to_poly_prime(e: Expr) -> Poly {
    go(&int(1), &e, Poly::nil())
}

/// `Expr.norm e`: `e.toPoly'.norm`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Expr.norm")]
pub fn expr_norm(e: Expr) -> Poly {
    norm(to_poly_prime(e))
}

/// `Poly.mul' p k`: each coefficient multiplied by `k`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.mul'", boxed)]
pub fn mul_prime(p: Poly, k: &Int) -> Poly {
    prepend(
        terms(&p)
            .into_iter()
            .map(|(k2, v)| (k.mul(&k2), v))
            .collect(),
        Poly::nil(),
    )
}

/// `Poly.mul p k`: `.nil` for `k = 0`, else `p.mul' k`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.mul", boxed)]
pub fn mul(p: Poly, k: &Int) -> Poly {
    if *k == int(0) {
        Poly::nil()
    } else {
        mul_prime(p, k)
    }
}

/// `Poly.leadCoeff p`: the first coefficient, `1` for `.nil`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.leadCoeff", boxed)]
pub fn lead_coeff(p: &Poly) -> Int {
    match p.view() {
        PolyView::Add { k, .. } => k.clone(),
        PolyView::Nil => int(1),
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "linarith/derived.rs"]
pub mod derived;
