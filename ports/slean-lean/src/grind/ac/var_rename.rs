//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/VarRename.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): renaming and collecting the variables of the AC solver's
//! sequences and expressions (`Lean.Grind.AC.Seq`, `.Expr`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::grind::var_rename::{FoundVars, collect_var, rename};
use lean_types::init::grind::ac::{Expr, ExprView, Seq, SeqView};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;
use lean_types::prelude::*;

/// `Seq.renameVars s f`.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.renameVars", boxed)]
pub fn seq_rename_vars(s: Seq, f: &VarRename) -> Seq {
    match s.view() {
        SeqView::Var { x } => Seq::var(rename(f, x)),
        SeqView::Cons { x, s: rest } => Seq::cons(rename(f, x), seq_rename_vars(rest.clone(), f)),
    }
}

/// `Expr.renameVars e f`.
#[lean_obj::lean_export("Lean.Grind.AC.Expr.renameVars", boxed)]
pub fn expr_rename_vars(e: Expr, f: &VarRename) -> Expr {
    match e.view() {
        ExprView::Var { x } => Expr::var(rename(f, x)),
        ExprView::Op { lhs, rhs } => Expr::op(
            expr_rename_vars(lhs.clone(), f),
            expr_rename_vars(rhs.clone(), f),
        ),
    }
}

/// `Seq.collectVars s acc`: the variables, in order.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.collectVars")]
pub fn seq_collect_vars(s: Seq, mut acc: FoundVars) -> FoundVars {
    let mut s = &s;
    loop {
        match s.view() {
            SeqView::Var { x } => return collect_var(x.clone(), acc),
            SeqView::Cons { x, s: rest } => {
                acc = collect_var(x.clone(), acc);
                s = rest;
            }
        }
    }
}

/// `Expr.collectVars e acc`: the variables, left to right.
#[lean_obj::lean_export("Lean.Grind.AC.Expr.collectVars")]
pub fn expr_collect_vars(e: Expr, acc: FoundVars) -> FoundVars {
    collect(&e, acc)
}

fn collect(e: &Expr, acc: FoundVars) -> FoundVars {
    match e.view() {
        ExprView::Var { x } => collect_var(x.clone(), acc),
        ExprView::Op { lhs, rhs } => collect(rhs, collect(lhs, acc)),
    }
}
