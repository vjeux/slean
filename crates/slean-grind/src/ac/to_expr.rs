//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/ToExpr.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): `ToExpr` for `AC.Seq` and `AC.Expr`. The instances stay
//! Lean's globals.
//!
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use lean_types::List;
use lean_types::init::grind::ac::{Expr as AcExpr, ExprView, Seq, SeqView};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use slean_sym::arith::to_expr::nat_to_expr;
use slean_sym::name;

name! {
    SEQ_VAR = "Lean.Grind.AC.Seq.var",
    SEQ_CONS = "Lean.Grind.AC.Seq.cons",
    EXPR_VAR = "Lean.Grind.AC.Expr.var",
    EXPR_OP = "Lean.Grind.AC.Expr.op",
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `ofSeq m`.
pub fn of_seq(m: Seq) -> Expr {
    seq_expr(&m)
}

fn seq_expr(m: &Seq) -> Expr {
    match m.view() {
        SeqView::Var { x } => Expr::app(konst(SEQ_VAR.get()), nat_to_expr(x)),
        SeqView::Cons { x, s } => Expr::app(
            Expr::app(konst(SEQ_CONS.get()), nat_to_expr(x)),
            seq_expr(s),
        ),
    }
}

/// `ofExpr m`.
pub fn of_expr(m: AcExpr) -> Expr {
    ac_expr(&m)
}

fn ac_expr(m: &AcExpr) -> Expr {
    match m.view() {
        ExprView::Var { x } => Expr::app(konst(EXPR_VAR.get()), nat_to_expr(x)),
        ExprView::Op { lhs, rhs } => {
            Expr::app(Expr::app(konst(EXPR_OP.get()), ac_expr(lhs)), ac_expr(rhs))
        }
    }
}
