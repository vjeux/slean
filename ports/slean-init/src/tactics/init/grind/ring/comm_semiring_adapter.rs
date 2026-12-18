//! Port of Lean v4.37.0's `src/Init/Grind/Ring/CommSemiringAdapter.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): commutative semiring expressions as ring polynomials (the
//! operations a semiring lacks map to `0`).

use super::comm_solver as cs;
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{
    Expr, ExprView, Mon, MonApi as _, Poly, PolyApi as _, Power, PowerApi as _,
};

/// `Expr.toPolyS e`: the commutative semiring normalization.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPolyS")]
pub fn to_poly_s(e: Expr) -> Poly {
    go_comm(&e)
}

fn go_comm(e: &Expr) -> Poly {
    match e.view() {
        ExprView::Num { k } => Poly::num(k.nat_abs().to_int()),
        ExprView::Var { i } => cs::poly_of_var(i.clone()),
        ExprView::Add { a, b } => cs::combine(go_comm(a), go_comm(b)),
        ExprView::Mul { a, b } => cs::poly_mul(go_comm(a), go_comm(b)),
        ExprView::Pow { a, k } => {
            if k.is_zero() {
                return Poly::num(Int::from_i64(1));
            }
            match a.view() {
                ExprView::Num { k: n } => Poly::num(n.nat_abs().pow(k).to_int()),
                ExprView::Var { i } => {
                    cs::of_mon(Mon::mult(Power::mk(i.clone(), k.clone()), Mon::unit()))
                }
                _ => cs::poly_pow(go_comm(a), k),
            }
        }
        ExprView::NatCast { k } => Poly::num(Nat::to_int(k)),
        ExprView::Sub { .. } | ExprView::Neg { .. } | ExprView::IntCast { .. } => {
            Poly::num(Int::from_i64(0))
        }
    }
}

/// `Expr.toPolyS_nc e`: the non-commutative semiring normalization.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPolyS_nc")]
pub fn to_poly_s_nc(e: Expr) -> Poly {
    go(&e)
}

fn go(e: &Expr) -> Poly {
    match e.view() {
        ExprView::Num { k } => Poly::num(k.nat_abs().to_int()),
        ExprView::Var { i } => cs::poly_of_var(i.clone()),
        ExprView::Add { a, b } => cs::combine(go(a), go(b)),
        ExprView::Mul { a, b } => cs::poly_mul_nc(go(a), go(b)),
        ExprView::Pow { a, k } => {
            // v4.36 added the `k = 0` case (before it, `x ^ 0` normalized to the monomial `x ^ 0`).
            if k.is_zero() {
                return Poly::num(Int::from_i64(1));
            }
            match a.view() {
                ExprView::Num { k: n } => Poly::num(n.nat_abs().pow(k).to_int()),
                ExprView::Var { i } => {
                    cs::of_mon(Mon::mult(Power::mk(i.clone(), k.clone()), Mon::unit()))
                }
                _ => cs::poly_pow_nc(go(a), k),
            }
        }
        ExprView::NatCast { k } => Poly::num(Nat::to_int(k)),
        ExprView::Sub { .. } | ExprView::Neg { .. } | ExprView::IntCast { .. } => {
            Poly::num(Int::from_i64(0))
        }
    }
}
