//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/VarRename.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): renaming and collecting the variables of the AC solver's
//! sequences and expressions (`Lean.Grind.AC.Seq`, `.Expr`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::grind::var_rename::{FoundVars, collect_var, rename};
use lean_types::init::grind::ac::{Expr, ExprApi, ExprView};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;

/// `Expr.renameVars e f`.
pub fn expr_rename_vars(e: Expr, f: &VarRename) -> Expr {
    match e.view() {
        ExprView::Var { x } => Expr::var(rename(f, x)),
        ExprView::Op { lhs, rhs } => Expr::op(
            expr_rename_vars(lhs.clone(), f),
            expr_rename_vars(rhs.clone(), f),
        ),
    }
}

/// `Expr.collectVars e acc`: the variables, left to right.
pub fn collect(e: &Expr, acc: FoundVars) -> FoundVars {
    match e.view() {
        ExprView::Var { x } => collect_var(x.clone(), acc),
        ExprView::Op { lhs, rhs } => collect(rhs, collect(lhs, acc)),
    }
}
