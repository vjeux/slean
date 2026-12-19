//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/VarRename.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): renaming and collecting the variables of the
//! cutsat solver's linear polynomials and expressions (`Int.Internal.Linear.Poly`, `.Expr`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::grind::var_rename::{FoundVars, collect_var, rename};
use lean_types::init::data::int::linear::{Expr, ExprView, Poly, PolyView};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;
use lean_types::prelude::*;

/// `Poly.renameVars p f`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.renameVars", boxed)]
pub fn poly_rename_vars(p: Poly, f: &VarRename) -> Poly {
    match p.view() {
        PolyView::Num { .. } => p,
        PolyView::Add { k, v, p: rest } => {
            Poly::add(k.clone(), rename(f, v), poly_rename_vars(rest.clone(), f))
        }
    }
}

/// `Expr.renameVars e f`.
#[lean_obj::lean_export("Int.Internal.Linear.Expr.renameVars", boxed)]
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

/// `Poly.collectVars p s`: the monomials' variables, in order.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.collectVars")]
pub fn poly_collect_vars(p: Poly, mut s: FoundVars) -> FoundVars {
    let mut p = &p;
    while let PolyView::Add { v, p: rest, .. } = p.view() {
        s = collect_var(v.clone(), s);
        p = rest;
    }
    s
}

/// `Expr.collectVars e s`: the variables, left to right.
#[lean_obj::lean_export("Int.Internal.Linear.Expr.collectVars")]
pub fn expr_collect_vars(e: Expr, s: FoundVars) -> FoundVars {
    collect(&e, s)
}

fn collect(e: &Expr, s: FoundVars) -> FoundVars {
    match e.view() {
        ExprView::Num { .. } => s,
        ExprView::Var { i } => collect_var(i.clone(), s),
        ExprView::Neg { a } | ExprView::MulL { a, .. } | ExprView::MulR { a, .. } => collect(a, s),
        ExprView::Add { a, b } | ExprView::Sub { a, b } => collect(b, collect(a, s)),
    }
}
