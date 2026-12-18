//! Port of Lean v4.37.0's `src/Init/Grind/Ring/FieldSolver.lean` (Copyright Lean FRO, LLC, Apache
//! 2.0): the field normalizer's elimination of inverses, `x⁻¹` atoms cancelled against `x` and
//! numeral inverses cleared into a denominator (`PolyQ`).

use super::comm_solver as cs;
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{
    Mon, MonView, Poly, PolyApi as _, PolyView, Power, PowerApi as _,
};
use lean_types::init::grind::ring::field_solver::{PolyQ, PolyQApi as _};
use lean_types::prelude::*;
use lean_types::{List, Prod};

/// `Mon.cancelInv x y m`: `x ^ a * y ^ b` in `m` (`y` denoting `x⁻¹`) cancelled down to the
/// difference of the exponents.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.cancelInv")]
pub fn mon_cancel_inv(x: Nat, y: Nat, m: Mon) -> Mon {
    cancel_inv_mon(&x, &y, m)
}

fn cancel_inv_mon(x: &Nat, y: &Nat, m: Mon) -> Mon {
    let a = cs::degree_of(&m, x);
    let b = cs::degree_of(&m, y);
    if x == y || a.is_zero() || b.is_zero() {
        return m;
    }
    let m2 = cs::mon_cancel_var(cs::mon_cancel_var(m, x), y);
    if a < b {
        cs::mon_mul_pow(Power::mk(y.clone(), b.sub(&a)), m2)
    } else if b < a {
        cs::mon_mul_pow(Power::mk(x.clone(), a.sub(&b)), m2)
    } else {
        m2
    }
}

/// `Poly.cancelInv.go x y p acc`: each monomial of `p` cancelled, the terms inserted into `acc`.
fn cancel_inv_go(x: &Nat, y: &Nat, p: &Poly, acc: Poly) -> Poly {
    let mut acc = acc;
    let mut cur = p.clone();
    loop {
        match cur.view() {
            PolyView::Num { k } => return cs::add_const(acc, k),
            PolyView::Add { k, v, p } => {
                acc = cs::poly_insert(k.clone(), cancel_inv_mon(x, y, v.clone()), acc);
                let next = p.clone();
                cur = next;
            }
        }
    }
}

/// `Poly.cancelInv.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.cancelInv.go")]
pub fn poly_cancel_inv_go(x: Nat, y: Nat, p: Poly, acc: Poly) -> Poly {
    cancel_inv_go(&x, &y, &p, acc)
}

/// `Poly.cancelInv x y p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.cancelInv")]
pub fn poly_cancel_inv(x: Nat, y: Nat, p: Poly) -> Poly {
    cancel_inv_go(&x, &y, &p, Poly::num(Int::from_i64(0)))
}

/// `Poly.cancelInvs p ainvs`: `cancelInv x y` for each `(y, x)` of `ainvs`, in order.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.cancelInvs")]
pub fn cancel_invs(p: Poly, ainvs: List<Prod<Nat, Nat>>) -> Poly {
    ainvs.iter().fold(p, |p, yx| {
        cancel_inv_go(yx.snd(), yx.fst(), &p, Poly::num(Int::from_i64(0)))
    })
}

/// `Poly.substInv p x c`: `x` (denoting `c⁻¹`) eliminated, `p` multiplied by `c ^ n` (`n` the
/// largest degree of `x`); `⟨p, 1⟩` for `c = 0`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.substInv", boxed)]
pub fn poly_subst_inv(p: Poly, x: &Nat, c: Nat) -> PolyQ {
    subst_inv(p, x, &c)
}

fn subst_inv(p: Poly, x: &Nat, c: &Nat) -> PolyQ {
    if c.is_zero() {
        return PolyQ::mk(p, Nat::small(1));
    }
    let n = cs::max_degree_of(&p, x);
    let cn = c.pow(&n);
    let num = cs::poly_cancel_var(&c.to_int(), x, cs::mul_const(&cn.to_int(), p));
    PolyQ::mk(num, cn)
}

/// `PolyQ.substInv q x c`: the numerator's `substInv`, the denominators multiplied.
#[lean_obj::lean_export("Lean.Grind.CommRing.PolyQ.substInv", boxed)]
pub fn poly_q_subst_inv(q: PolyQ, x: &Nat, c: Nat) -> PolyQ {
    q_subst_inv(q, x, &c)
}

fn q_subst_inv(q: PolyQ, x: &Nat, c: &Nat) -> PolyQ {
    let q2 = subst_inv(q.num().clone(), x, c);
    PolyQ::mk(q2.num().clone(), q.den().mul(q2.den()))
}

/// Lean's derived `BEq Mon`.
fn mon_eq(a: &Mon, b: &Mon) -> bool {
    let (mut a, mut b) = (a.clone(), b.clone());
    loop {
        match (a.view(), b.view()) {
            (MonView::Unit, MonView::Unit) => return true,
            (MonView::Mult { p: p1, m: m1 }, MonView::Mult { p: p2, m: m2 }) => {
                if p1.x() != p2.x() || p1.k() != p2.k() {
                    return false;
                }
                let (m1, m2) = (m1.clone(), m2.clone());
                a = m1;
                b = m2;
            }
            _ => return false,
        }
    }
}

/// Lean's derived `BEq Poly`.
fn poly_eq(a: &Poly, b: &Poly) -> bool {
    let (mut a, mut b) = (a.clone(), b.clone());
    loop {
        match (a.view(), b.view()) {
            (PolyView::Num { k: k1 }, PolyView::Num { k: k2 }) => return k1 == k2,
            (
                PolyView::Add {
                    k: k1,
                    v: v1,
                    p: p1,
                },
                PolyView::Add {
                    k: k2,
                    v: v2,
                    p: p2,
                },
            ) => {
                if k1 != k2 || !mon_eq(v1, v2) {
                    return false;
                }
                let (p1, p2) = (p1.clone(), p2.clone());
                a = p1;
                b = p2;
            }
            _ => return false,
        }
    }
}

/// `PolyQ.reduce q`: numerator and denominator divided by their gcd, when that is exact.
#[lean_obj::lean_export("Lean.Grind.CommRing.PolyQ.reduce")]
pub fn poly_q_reduce(q: PolyQ) -> PolyQ {
    let g = cs::gcd_coeffs(q.num()).gcd(q.den());
    if g <= Nat::small(1) {
        return q;
    }
    let gi = g.to_int();
    let num = cs::div_const(q.num().clone(), &gi);
    let den = q.den().div(&g);
    if poly_eq(&cs::mul_const(&gi, num.clone()), q.num()) && den.mul(&g) == *q.den() {
        PolyQ::mk(num, den)
    } else {
        q
    }
}

/// `Poly.toPolyQ p invs ainvs`: the inverse atoms cancelled, the numeral inverses substituted, the
/// result reduced.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.toPolyQ")]
pub fn poly_to_poly_q(p: Poly, invs: List<Prod<Nat, Nat>>, ainvs: List<Prod<Nat, Nat>>) -> PolyQ {
    let q0 = PolyQ::mk(cancel_invs(p, ainvs), Nat::small(1));
    poly_q_reduce(
        invs.iter()
            .fold(q0, |q, xc| q_subst_inv(q, xc.fst(), xc.snd())),
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "field_solver/derived.rs"]
pub mod derived;
