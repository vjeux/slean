//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/VarRename.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): renaming and collecting the variables of the
//! linear arithmetic solver's polynomials and expressions (`Lean.Grind.Linarith.Poly`, `.Expr`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::grind::var_rename::{FoundVars, collect_var, rename};
use lean_types::init::grind::ordered::linarith::{Expr, ExprApi, ExprView};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;

/// `Expr.renameVars e f`.
pub fn expr_rename_vars(e: Expr, f: &VarRename) -> Expr {
    let r = |a: &Expr| expr_rename_vars(a.clone(), f);
    match e.view() {
        ExprView::Zero => e,
        ExprView::Var { i } => Expr::var(rename(f, i)),
        ExprView::Neg { a } => Expr::neg(r(a)),
        ExprView::Add { a, b } => Expr::add(r(a), r(b)),
        ExprView::Sub { a, b } => Expr::sub(r(a), r(b)),
        ExprView::NatMul { k, a } => Expr::nat_mul(k.clone(), r(a)),
        ExprView::IntMul { k, a } => Expr::int_mul(k.clone(), r(a)),
    }
}

/// `Expr.collectVars e s`: the variables, left to right.
pub fn collect(e: &Expr, s: FoundVars) -> FoundVars {
    match e.view() {
        ExprView::Zero => s,
        ExprView::Var { i } => collect_var(i.clone(), s),
        ExprView::Neg { a } | ExprView::NatMul { a, .. } | ExprView::IntMul { a, .. } => {
            collect(a, s)
        }
        ExprView::Add { a, b } | ExprView::Sub { a, b } => collect(b, collect(a, s)),
    }
}
