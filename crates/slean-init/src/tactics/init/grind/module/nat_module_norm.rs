//! Port of Lean v4.36.0's `src/Init/Grind/Module/NatModuleNorm.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): natural-number module expressions as `linarith` linear combinations (the
//! operations a `NatModule` lacks map to `.nil`).

use crate::tactics::init::grind::ordered::linarith;
use lean_obj::Int;
use lean_types::init::grind::ordered::linarith::{Expr, ExprView, Poly, PolyApi as _};

/// `Expr.toPolyN e`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Expr.toPolyN")]
pub fn to_poly_n(e: Expr) -> Poly {
    go(&e)
}

fn go(e: &Expr) -> Poly {
    match e.view() {
        ExprView::Sub { .. } | ExprView::Neg { .. } | ExprView::IntMul { .. } | ExprView::Zero => {
            Poly::nil()
        }
        ExprView::Var { i } => Poly::add(Int::from_i64(1), i.clone(), Poly::nil()),
        ExprView::Add { a, b } => linarith::combine(go(a), go(b)),
        ExprView::NatMul { k, a } => linarith::mul(go(a), &k.to_int()),
    }
}
