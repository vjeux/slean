//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/VarRename.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): renaming and collecting the variables of the commutative ring
//! solver's `Power`, `Mon`, `Poly` and `Expr` (`Lean.Meta.Tactic.Grind.VarRename`'s `VarRename`
//! and `VarCollector`).
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through lean-calls;
//! its C entries are generated (`ports.txt`, `gen/exports.rs`).

use lean_containers::HashMapExt;
use lean_obj::Nat;
use lean_types::init::grind::ring::comm_solver::{
    Expr, ExprView, Mon, MonView, Poly, PolyView, Power,
};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;
use lean_types::prelude::*;

/// `VarCollector`'s state.
type Vars = lean_types::lean_std::data::hash_set::basic::HashSet<Nat>;

/// `f x` for `f : VarRename`, a one-field structure, so its `map : Std.HashMap Var Var` itself:
/// `f.map[x]?.getD 0`.
pub(crate) fn rename_var(f: &VarRename, x: &Nat) -> Nat {
    f.map().get(x).cloned().unwrap_or_else(|| Nat::small(0))
}

/// `Power.renameVars pw f`: `{ pw with x := f pw.x }`.
pub fn power_rename_vars(pw: &Power, f: &VarRename) -> Power {
    Power::mk(rename_var(f, pw.x()), pw.k().clone())
}

/// `Mon.renameVars m f`.
pub fn mon_rename_vars(m: &Mon, f: &VarRename) -> Mon {
    match m.view() {
        MonView::Unit => Mon::unit(),
        MonView::Mult { p, m } => Mon::mult(power_rename_vars(p, f), mon_rename_vars(m, f)),
    }
}

/// `Poly.renameVars p f`.
pub fn poly_rename_vars(p: &Poly, f: &VarRename) -> Poly {
    match p.view() {
        PolyView::Num { .. } => p.clone(),
        PolyView::Add { k, v, p } => {
            Poly::add(k.clone(), mon_rename_vars(v, f), poly_rename_vars(p, f))
        }
    }
}

/// `Expr.renameVars e f`.
pub fn expr_rename_vars(e: &Expr, f: &VarRename) -> Expr {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => e.clone(),
        ExprView::Var { i } => Expr::var(rename_var(f, i)),
        ExprView::Neg { a } => Expr::neg(expr_rename_vars(a, f)),
        ExprView::Add { a, b } => Expr::add(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Sub { a, b } => Expr::sub(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Mul { a, b } => Expr::mul(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Pow { a, k } => Expr::pow(expr_rename_vars(a, f), k.clone()),
    }
}

/// `Power.collectVars pw s`.
pub fn power_collect_vars(pw: &Power, s: Vars) -> Vars {
    crate::grind::var_rename::collect_var(pw.x().clone(), s)
}

/// `Mon.collectVars m s`: the powers' variables, in order.
pub fn mon_collect_vars(mut m: &Mon, mut s: Vars) -> Vars {
    while let MonView::Mult { p, m: rest } = m.view() {
        s = power_collect_vars(p, s);
        m = rest;
    }
    s
}

/// `Poly.collectVars p s`: the monomials' variables, in order.
pub fn poly_collect_vars(mut p: &Poly, mut s: Vars) -> Vars {
    while let PolyView::Add { v, p: rest, .. } = p.view() {
        s = mon_collect_vars(v, s);
        p = rest;
    }
    s
}

/// `Expr.collectVars e s`: the variables, left to right.
pub fn expr_collect_vars(e: &Expr, s: Vars) -> Vars {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => s,
        ExprView::Var { i } => crate::grind::var_rename::collect_var(i.clone(), s),
        ExprView::Neg { a } | ExprView::Pow { a, .. } => expr_collect_vars(a, s),
        ExprView::Add { a, b } | ExprView::Sub { a, b } | ExprView::Mul { a, b } => {
            expr_collect_vars(b, expr_collect_vars(a, s))
        }
    }
}

// ----- C entries' signatures (gen/exports.rs, from ports.txt): owned arguments by value.

#[lean_obj::lean_export("Lean.Grind.CommRing.Power.renameVars", boxed)]
pub fn entry_power_rename_vars(pw: Power, f: &VarRename) -> Power {
    power_rename_vars(&pw, f)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.renameVars", boxed)]
pub fn entry_mon_rename_vars(m: Mon, f: &VarRename) -> Mon {
    mon_rename_vars(&m, f)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.renameVars", boxed)]
pub fn entry_poly_rename_vars(p: Poly, f: &VarRename) -> Poly {
    poly_rename_vars(&p, f)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.renameVars", boxed)]
pub fn entry_expr_rename_vars(e: Expr, f: &VarRename) -> Expr {
    expr_rename_vars(&e, f)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Power.collectVars")]
pub fn entry_power_collect_vars(pw: Power, s: Vars) -> Vars {
    power_collect_vars(&pw, s)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.collectVars")]
pub fn entry_mon_collect_vars(m: Mon, s: Vars) -> Vars {
    mon_collect_vars(&m, s)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.collectVars")]
pub fn entry_poly_collect_vars(p: Poly, s: Vars) -> Vars {
    poly_collect_vars(&p, s)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.collectVars")]
pub fn entry_expr_collect_vars(e: Expr, s: Vars) -> Vars {
    expr_collect_vars(&e, s)
}

/// `s.toArray` of a set of variables (in its iteration order).
pub(crate) fn vars_to_array(s: &Vars) -> Vec<Nat> {
    use lean_containers::HashSetExt;
    s.fold(Vec::new(), |mut v, x| {
        v.push(x.clone());
        v
    })
}
