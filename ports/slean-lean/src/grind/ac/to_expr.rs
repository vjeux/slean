//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/ToExpr.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): `ToExpr` for `AC.Seq` and `AC.Expr`. The instances stay
//! Lean's globals.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).
use crate::sym::arith::to_expr::nat_to_expr;
use lean_obj::Nat;
use lean_types::List;
use lean_types::init::grind::ac::{Expr as AcExpr, ExprView, Seq};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use slean_base::ac::Seq as Block;
use slean_base::number::Natural;
use slean_init::tactics::init::grind::ac::block;

names! {
    SEQ_VAR = "Lean.Grind.AC.Seq.var";
    SEQ_CONS = "Lean.Grind.AC.Seq.cons";
    EXPR_VAR = "Lean.Grind.AC.Expr.var";
    EXPR_OP = "Lean.Grind.AC.Expr.op";
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `toExpr (s.renameVars f)`
pub(super) fn seq_expr(s: &Block, f: &impl Fn(&Natural) -> Nat) -> Expr {
    let mut xs = s.numbers().into_iter().rev().map(|x| nat_to_expr(&f(&x)));
    let last = xs.next().expect("a variable");
    let cons = |s, x| Expr::app(Expr::app(konst(SEQ_CONS.get()), x), s);
    xs.fold(Expr::app(konst(SEQ_VAR.get()), last), cons)
}

/// `toExpr (e.renameVars f)`
pub(super) fn expr_of(e: &AcExpr, f: &impl Fn(&Natural) -> Nat) -> Expr {
    match e.view() {
        ExprView::Var { x } => Expr::app(konst(EXPR_VAR.get()), nat_to_expr(&f(&x.into()))),
        ExprView::Op { lhs, rhs } => {
            let op = Expr::app(konst(EXPR_OP.get()), expr_of(lhs, f));
            Expr::app(op, expr_of(rhs, f))
        }
    }
}

/// `ofSeq m`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.ofSeq", lends = [0])]
pub fn of_seq(m: &Seq) -> Expr {
    seq_expr(&block(m), &|x| x.into())
}

/// `ofExpr m`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.ofExpr", lends = [0])]
pub fn of_expr(m: &AcExpr) -> Expr {
    expr_of(m, &|x| x.into())
}

mod to_expr_paps {
    lean_obj::import! {
        pub pap fn of_seq() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_AC_ofSeq" / 1;
        pub pap fn of_expr() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_AC_ofExpr" / 1;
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

/// `AC.instToExprSeq`: `{ toExpr := ofSeq, toTypeExpr := mkConst ``AC.Seq }`, built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.AC.instToExprSeq",
    module = "Lean.Meta.Tactic.Grind.AC.ToExpr"
)]
pub fn inst_to_expr_seq() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
        to_expr_dict(to_expr_paps::of_seq(), &["Lean", "Grind", "AC", "Seq"])
    });
    V.get().clone()
}

/// `AC.instToExprExpr`: `{ toExpr := ofExpr, toTypeExpr := mkConst ``AC.Expr }`, built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.AC.instToExprExpr",
    module = "Lean.Meta.Tactic.Grind.AC.ToExpr"
)]
pub fn inst_to_expr_expr() -> lean_obj::Obj {
    static V: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
        to_expr_dict(to_expr_paps::of_expr(), &["Lean", "Grind", "AC", "Expr"])
    });
    V.get().clone()
}
