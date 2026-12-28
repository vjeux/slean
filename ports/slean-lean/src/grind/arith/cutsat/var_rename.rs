//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/VarRename.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): renaming and collecting the variables of the
//! cutsat solver's linear polynomials and expressions (`Int.Internal.Linear.Poly`, `.Expr`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::grind::var_rename::{FoundVars, collect_var, rename};
use lean_types::init::data::int::linear::{Expr, ExprApi, ExprView};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;

/// `Expr.renameVars e f`.
pub fn expr_rename_vars(e: Expr, f: &VarRename) -> Expr {
    let r = |a: &Expr| expr_rename_vars(a.clone(), f);
    match e.view() {
        ExprView::Num { .. } => e,
        ExprView::Var { i } => Expr::var(rename(f, i)),
        ExprView::Neg { a } => Expr::neg(r(a)),
        ExprView::Add { a, b } => Expr::add(r(a), r(b)),
        ExprView::Sub { a, b } => Expr::sub(r(a), r(b)),
        ExprView::MulL { k, a } => Expr::mul_l(k.clone(), r(a)),
        ExprView::MulR { a, k } => Expr::mul_r(r(a), k.clone()),
    }
}

/// `Expr.collectVars e s`: the variables, left to right.
pub fn collect(e: &Expr, s: FoundVars) -> FoundVars {
    match e.view() {
        ExprView::Num { .. } => s,
        ExprView::Var { i } => collect_var(i.clone(), s),
        ExprView::Neg { a } | ExprView::MulL { a, .. } | ExprView::MulR { a, .. } => collect(a, s),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => collect(b, collect(a, s)),
    }
}
