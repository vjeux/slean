//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/VarRename.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): renaming and collecting the variables of the
//! linear arithmetic solver's polynomials and expressions (`Lean.Grind.Linarith.Poly`, `.Expr`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::grind::var_rename::{FoundVars, collect_var, rename};
use lean_types::init::grind::ordered::linarith::{Expr, ExprView, Poly, PolyView};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;
use lean_types::prelude::*;

/// `Poly.renameVars p f`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.renameVars", boxed)]
pub fn poly_rename_vars(p: Poly, f: &VarRename) -> Poly {
    match p.view() {
        PolyView::Nil => p,
        PolyView::Add { k, v, p: rest } => {
            Poly::add(k.clone(), rename(f, v), poly_rename_vars(rest.clone(), f))
        }
    }
}

/// `Expr.renameVars e f`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Expr.renameVars", boxed)]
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

/// `Poly.collectVars p s`: the monomials' variables, in order.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.collectVars")]
pub fn poly_collect_vars(p: Poly, mut s: FoundVars) -> FoundVars {
    let mut p = &p;
    while let PolyView::Add { v, p: rest, .. } = p.view() {
        s = collect_var(v.clone(), s);
        p = rest;
    }
    s
}

/// `Expr.collectVars e s`: the variables, left to right.
#[lean_obj::lean_export("Lean.Grind.Linarith.Expr.collectVars")]
pub fn expr_collect_vars(e: Expr, s: FoundVars) -> FoundVars {
    collect(&e, s)
}

fn collect(e: &Expr, s: FoundVars) -> FoundVars {
    match e.view() {
        ExprView::Zero => s,
        ExprView::Var { i } => collect_var(i.clone(), s),
        ExprView::Neg { a } | ExprView::NatMul { a, .. } | ExprView::IntMul { a, .. } => {
            collect(a, s)
        }
        ExprView::Add { a, b } | ExprView::Sub { a, b } => collect(b, collect(a, s)),
    }
}
