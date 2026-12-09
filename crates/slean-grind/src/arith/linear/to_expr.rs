//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/ToExpr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): `ToExpr` for `Linarith.Poly` and
//! `Linarith.Expr`. The instances stay Lean's globals.
//!
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use lean_types::List;
use lean_types::init::grind::ordered::linarith::{Expr as LinExpr, ExprView, Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use slean_sym::arith::to_expr::{int_to_expr, nat_to_expr};
use slean_sym::name;

name! {
    POLY_NIL = "Lean.Grind.Linarith.Poly.nil",
    POLY_ADD = "Lean.Grind.Linarith.Poly.add",
    EXPR_ZERO = "Lean.Grind.Linarith.Expr.zero",
    EXPR_VAR = "Lean.Grind.Linarith.Expr.var",
    EXPR_ADD = "Lean.Grind.Linarith.Expr.add",
    EXPR_SUB = "Lean.Grind.Linarith.Expr.sub",
    EXPR_NEG = "Lean.Grind.Linarith.Expr.neg",
    EXPR_NAT_MUL = "Lean.Grind.Linarith.Expr.natMul",
    EXPR_INT_MUL = "Lean.Grind.Linarith.Expr.intMul",
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `ofPoly p`.
pub fn of_poly(p: Poly) -> Expr {
    poly_expr(&p)
}

fn poly_expr(p: &Poly) -> Expr {
    match p.view() {
        PolyView::Nil => konst(POLY_NIL.get()),
        PolyView::Add { k, v, p } => apps(
            konst(POLY_ADD.get()),
            [int_to_expr(k), nat_to_expr(v), poly_expr(p)],
        ),
    }
}

/// `ofLinExpr e`.
pub fn of_lin_expr(e: LinExpr) -> Expr {
    lin_expr(&e)
}

fn lin_expr(e: &LinExpr) -> Expr {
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
