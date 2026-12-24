//! `toExpr` of the linear expressions, constraints and polynomials with which `simp +arith` and `grind` prove by
//! reflection, on Lean's objects (Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/Arith/Nat/Basic.lean` and `Int/Basic.lean`,
//! Copyright Amazon.com, Inc. or its affiliates, Apache 2.0). The terms are `slean_term::form::linear`'s; `simp +arith`
//! itself is the engine's (`slean_meta_arena::simp_arith`).

use crate::data::vocab::expr::mk_nat_lit;
use crate::sym::arith::to_expr::int_to_expr;
use lean_types::init::data::int::linear::{
    Expr as IntExpr, ExprView as IntExprView, Poly as IntPoly, PolyView as IntPolyView,
};
use lean_types::init::data::nat::internal::linear::{
    Expr as NatExpr, ExprCnstr as NatCnstr, ExprCnstrApi as _, ExprView as NatExprView,
};
use lean_types::lean::expr::Expr;
use slean_leanobj::form::{Kept, Objects, Term};
use slean_term::form::linear::{
    INT_LINEAR, Linear, NAT_LINEAR, int_poly, linear_expr, nat_linear_cnstr,
};

fn nat_node<'e, 'a>(f: &mut Objects<'a>, e: &'e NatExpr) -> Linear<&'e NatExpr, Term<'a>> {
    match e.view() {
        NatExprView::Num { v } => Linear::Num(f.term(mk_nat_lit(v.clone()))),
        NatExprView::Var { i } => Linear::Var(f.term(mk_nat_lit(i.clone()))),
        NatExprView::Add { a, b } => Linear::Add(a, b),
        NatExprView::MulL { k, a } => Linear::MulL(f.term(mk_nat_lit(k.clone())), a),
        NatExprView::MulR { a, k } => Linear::MulR(a, f.term(mk_nat_lit(k.clone()))),
        _ => unreachable!("Nat.Internal.Linear.Expr has five constructors"),
    }
}

fn int_node<'e, 'a>(f: &mut Objects<'a>, e: &'e IntExpr) -> Linear<&'e IntExpr, Term<'a>> {
    match e.view() {
        IntExprView::Num { v } => Linear::Num(f.term(int_to_expr(v))),
        IntExprView::Var { i } => Linear::Var(f.term(mk_nat_lit(i.clone()))),
        IntExprView::Neg { a } => Linear::Neg(a),
        IntExprView::Add { a, b } => Linear::Add(a, b),
        IntExprView::Sub { a, b } => Linear::Sub(a, b),
        IntExprView::MulL { k, a } => Linear::MulL(f.term(int_to_expr(k)), a),
        IntExprView::MulR { a, k } => Linear::MulR(a, f.term(int_to_expr(k))),
        _ => unreachable!("Int.Internal.Linear.Expr has seven constructors"),
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Nat.LinearExpr.toExpr")]
    pub fn nat_linear_expr_to_expr(e: NatExpr) -> Expr {
        let mut kept = Kept::default();
        let f = &mut Objects::new(&mut kept);
        linear_expr(f, &NAT_LINEAR, &e, &nat_node).0.clone()
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Nat.LinearCnstr.toExpr")]
    pub fn nat_linear_cnstr_to_expr(c: NatCnstr) -> Expr {
        let mut kept = Kept::default();
        let f = &mut Objects::new(&mut kept);
        let [l, r] = [c.lhs(), c.rhs()].map(|e| linear_expr(f, &NAT_LINEAR, e, &nat_node));
        nat_linear_cnstr(f, c.eq(), l, r).0.clone()
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ofPoly")]
    pub fn int_of_poly(p: IntPoly) -> Expr {
        let mut kept = Kept::default();
        let f = &mut Objects::new(&mut kept);
        let (mut p, mut monomials) = (&p, Vec::new());
        loop {
            match p.view() {
                IntPolyView::Add { k, v, p: rest } => {
                    monomials.push((f.term(int_to_expr(k)), f.term(mk_nat_lit(v.clone()))));
                    p = rest;
                }
                IntPolyView::Num { k } => {
                    let k = f.term(int_to_expr(k));
                    return int_poly(f, &monomials, k).0.clone();
                }
                _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
            }
        }
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ofLinearExpr")]
    pub fn int_of_linear_expr(e: IntExpr) -> Expr {
        let mut kept = Kept::default();
        let f = &mut Objects::new(&mut kept);
        linear_expr(f, &INT_LINEAR, &e, &int_node).0.clone()
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "arith/derived.rs"]
pub mod derived;
