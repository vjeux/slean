//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/ToExpr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): `ToExpr` for `Linarith.Poly` and
//! `Linarith.Expr`. The instances stay Lean's globals.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).
use crate::grind::util::apps;
use crate::sym::arith::to_expr::{int_to_expr, nat_to_expr};
use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::init::grind::ordered::linarith::{Expr as LinExpr, ExprView, Poly};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use slean_base::linarith::Poly as Block;
use slean_base::number::{Integer, Natural};
use slean_init::tactics::init::grind::ordered::linarith::block;

names! {
    POLY_NIL = "Lean.Grind.Linarith.Poly.nil";
    POLY_ADD = "Lean.Grind.Linarith.Poly.add";
    EXPR_ZERO = "Lean.Grind.Linarith.Expr.zero";
    EXPR_VAR = "Lean.Grind.Linarith.Expr.var";
    EXPR_ADD = "Lean.Grind.Linarith.Expr.add";
    EXPR_SUB = "Lean.Grind.Linarith.Expr.sub";
    EXPR_NEG = "Lean.Grind.Linarith.Expr.neg";
    EXPR_NAT_MUL = "Lean.Grind.Linarith.Expr.natMul";
    EXPR_INT_MUL = "Lean.Grind.Linarith.Expr.intMul";
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `toExpr p`
pub(super) fn poly_expr(p: &Block) -> Expr {
    let add = |rest, (k, x): &(Integer, Natural)| {
        let (k, x) = (int_to_expr(&Int::from(k)), nat_to_expr(&Nat::from(x)));
        apps(konst(POLY_ADD.get()), [k, x, rest])
    };
    p.terms().iter().rev().fold(konst(POLY_NIL.get()), add)
}

/// `ofPoly p`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.ofPoly", lends = [0])]
pub fn of_poly(p: &Poly) -> Expr {
    poly_expr(&block(p))
}

/// `ofLinExpr e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.ofLinExpr", lends = [0])]
pub fn lin_expr(e: &LinExpr) -> Expr {
    let bin = |c: &Name, a: &LinExpr, b: &LinExpr| apps(konst(c), [lin_expr(a), lin_expr(b)]);
    match e.view() {
        ExprView::Zero => konst(EXPR_ZERO.get()),
        ExprView::Var { i } => apps(konst(EXPR_VAR.get()), [nat_to_expr(i)]),
        ExprView::Add { a, b } => bin(EXPR_ADD.get(), a, b),
        ExprView::Sub { a, b } => bin(EXPR_SUB.get(), a, b),
        ExprView::Neg { a } => apps(konst(EXPR_NEG.get()), [lin_expr(a)]),
        ExprView::NatMul { k, a } => apps(konst(EXPR_NAT_MUL.get()), [nat_to_expr(k), lin_expr(a)]),
        ExprView::IntMul { k, a } => apps(konst(EXPR_INT_MUL.get()), [int_to_expr(k), lin_expr(a)]),
    }
}

mod to_expr_paps {
    lean_obj::import! {
        pub pap fn of_poly() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_ofPoly" / 1;
        pub pap fn of_lin_expr() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_ofLinExpr" / 1;
    }
}

fn to_expr_dict(f: lean_obj::closure::Closure, ty: &[&str]) -> lean_obj::Obj {
    use lean_obj::Value;
    let n = ty
        .iter()
        .fold(lean_types::init::prelude::Name::anonymous(), |p, s| {
            lean_types::init::prelude::Name::str(p, lean_obj::LString::new(s))
        });
    let t = lean_types::lean::expr::Expr::r#const(n, lean_types::List::nil());
    lean_obj::Obj::new_ctor(0, [f.into_obj(), t.into_obj()], 0).finish()
}

/// `Linear.instToExprPoly`: `{ toExpr := ofPoly, toTypeExpr := mkConst ``Poly }`, built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instToExprPoly",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.ToExpr"
)]
pub fn inst_to_expr_poly() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
        to_expr_dict(
            to_expr_paps::of_poly(),
            &["Lean", "Grind", "Linarith", "Poly"],
        )
    });
    V.get().clone()
}

/// `Linear.instToExprExpr`: `{ toExpr := ofLinExpr, toTypeExpr := mkConst ``Linarith.Expr }`,
/// built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instToExprExpr",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.ToExpr"
)]
pub fn inst_to_expr_expr() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
        to_expr_dict(
            to_expr_paps::of_lin_expr(),
            &["Lean", "Grind", "Linarith", "Expr"],
        )
    });
    V.get().clone()
}
