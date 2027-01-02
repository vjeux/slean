//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/VarRename.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): collecting the variables of the AC solver's
//! expressions (`Lean.Grind.AC.Expr`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::grind::var_rename::{FoundVars, collect_var};
use lean_types::init::grind::ac::{Expr, ExprView};

/// `Expr.collectVars e acc`: the variables, left to right.
pub fn collect(e: &Expr, acc: FoundVars) -> FoundVars {
    match e.view() {
        ExprView::Var { x } => collect_var(x.clone(), acc),
        ExprView::Op { lhs, rhs } => collect(rhs, collect(lhs, acc)),
    }
}
