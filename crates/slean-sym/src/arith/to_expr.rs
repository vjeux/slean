//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/ToExpr.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `ToExpr` instances for the commutative ring solver's `Power`,
//! `Mon`, `Poly` and `Expr`. The instances themselves stay Lean's globals.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use crate::name;
use lean_calls::lean::expr::mk_nat_lit;
use lean_calls::lean::level::of_nat as level_of_nat;
use lean_calls::lean::to_expr::inst_to_expr_int_mk_nat;
use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::init::grind::ring::comm_solver::{
    Expr as RExpr, ExprView, Mon, MonView, Poly, PolyView, Power,
};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::prelude::*;

name! {
    POWER_MK = "Lean.Grind.CommRing.Power.mk",
    MON_UNIT = "Lean.Grind.CommRing.Mon.unit",
    MON_MULT = "Lean.Grind.CommRing.Mon.mult",
    POLY_NUM = "Lean.Grind.CommRing.Poly.num",
    POLY_ADD = "Lean.Grind.CommRing.Poly.add",
    EXPR_NUM = "Lean.Grind.CommRing.Expr.num",
    EXPR_INT_CAST = "Lean.Grind.CommRing.Expr.intCast",
    EXPR_NAT_CAST = "Lean.Grind.CommRing.Expr.natCast",
    EXPR_VAR = "Lean.Grind.CommRing.Expr.var",
    EXPR_ADD = "Lean.Grind.CommRing.Expr.add",
    EXPR_MUL = "Lean.Grind.CommRing.Expr.mul",
    EXPR_SUB = "Lean.Grind.CommRing.Expr.sub",
    EXPR_NEG = "Lean.Grind.CommRing.Expr.neg",
    EXPR_POW = "Lean.Grind.CommRing.Expr.pow",
    NEG_NEG = "Neg.neg",
    INT = "Int",
    INT_INST_NEG = "Int.instNegInt",
}

/// `mkConst n` (no universe levels).
fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `toExpr n` for `n : Nat`: `mkNatLit n`.
pub fn nat_to_expr(n: &Nat) -> Expr {
    mk_nat_lit(n.clone())
}

/// `toExpr i` for `i : Int` (`Lean/ToExpr.lean`): `OfNat.ofNat` of `i`, negated when `i < 0`.
pub fn int_to_expr(i: &Int) -> Expr {
    if *i >= Int::from_i64(0) {
        return inst_to_expr_int_mk_nat(i.to_nat());
    }
    let n = inst_to_expr_int_mk_nat(i.neg().to_nat());
    let levels: List<Level> = List::cons(level_of_nat(&Nat::small(0)), List::nil());
    let neg_fn = Expr::r#const(NEG_NEG.get().clone(), levels);
    apps(neg_fn, [konst(INT.get()), konst(INT_INST_NEG.get()), n])
}

/// `ofPower p`: `Power.mk x k`.
pub fn of_power(p: Power) -> Expr {
    apps(
        konst(POWER_MK.get()),
        [nat_to_expr(p.x()), nat_to_expr(p.k())],
    )
}

/// `ofMon m`.
pub fn of_mon(m: Mon) -> Expr {
    mon_expr(&m)
}

fn mon_expr(m: &Mon) -> Expr {
    match m.view() {
        MonView::Unit => konst(MON_UNIT.get()),
        MonView::Mult { p, m } => apps(konst(MON_MULT.get()), [of_power(p.clone()), mon_expr(m)]),
    }
}

/// `ofPoly p`.
pub fn of_poly(p: Poly) -> Expr {
    poly_expr(&p)
}

fn poly_expr(p: &Poly) -> Expr {
    match p.view() {
        PolyView::Num { k } => apps(konst(POLY_NUM.get()), [int_to_expr(k)]),
        PolyView::Add { k, v, p } => apps(
            konst(POLY_ADD.get()),
            [int_to_expr(k), mon_expr(v), poly_expr(p)],
        ),
    }
}

/// `ofRingExpr e`.
pub fn of_ring_expr(e: RExpr) -> Expr {
    ring_expr(&e)
}

fn ring_expr(e: &RExpr) -> Expr {
    let un = |c: &Name, a: Expr| apps(konst(c), [a]);
    let bin = |c: &Name, a: &RExpr, b: &RExpr| apps(konst(c), [ring_expr(a), ring_expr(b)]);
    match e.view() {
        ExprView::Num { k } => un(EXPR_NUM.get(), int_to_expr(k)),
        ExprView::IntCast { k } => un(EXPR_INT_CAST.get(), int_to_expr(k)),
        ExprView::NatCast { k } => un(EXPR_NAT_CAST.get(), nat_to_expr(k)),
        ExprView::Var { i } => un(EXPR_VAR.get(), nat_to_expr(i)),
        ExprView::Add { a, b } => bin(EXPR_ADD.get(), a, b),
        ExprView::Mul { a, b } => bin(EXPR_MUL.get(), a, b),
        ExprView::Sub { a, b } => bin(EXPR_SUB.get(), a, b),
        ExprView::Neg { a } => un(EXPR_NEG.get(), ring_expr(a)),
        ExprView::Pow { a, k } => apps(konst(EXPR_POW.get()), [ring_expr(a), nat_to_expr(k)]),
    }
}
