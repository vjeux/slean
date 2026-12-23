//! Port of Lean v4.37.0's `src/Std/Tactic/BVDecide/Bitblast/Substitute.lean` (Copyright (c) 2026
//! Lean FRO, LLC, Apache 2.0, new in 4.37): unverified substitution of the atoms of reflected bit
//! vector expressions, constant folding the new expression as it is built.

use std::collections::HashMap;

use crate::arith::num::test_bit;
use lean_obj::{Nat, Value};
use lean_types::init::prelude::{BitVec, BitVecApi, FinApi};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBinPred, BVExpr, BVExprView, BVLogicalExpr, BVLogicalExprView, BVPred, BVPredApi, BVPredView,
    Gate,
};

use super::bv_expr::computed as c;
use super::efficient_eval as ev;

/// `AtomSubstitution`: what an atom is replaced with.
pub trait AtomSubstitution {
    /// `bvAtom subst w idx`: the expression the bit vector atom `idx` (of width `w`) becomes.
    fn bv_atom(&self, w: &Nat, idx: &Nat) -> Option<BVExpr>;
    /// `boolAtom subst idx`: the expression the Boolean atom `idx` becomes (`none` by default).
    fn bool_atom(&self, _idx: &Nat) -> Option<BVLogicalExpr> {
        None
    }
}

/// `Substitute.Cache`, keyed by object: `substM` is a function of the expression, so a structurally
/// equal expression at another address only costs its recomputation.
struct Subst<'a, A: AtomSubstitution> {
    subst: &'a A,
    expr_map: HashMap<usize, (BVExpr, BVExpr)>,
    logical_map: HashMap<usize, (BVLogicalExpr, BVLogicalExpr)>,
}

fn bv_val(v: &BitVec) -> Nat {
    v.to_fin().val().clone()
}

fn mk_bv(n: Nat) -> BitVec {
    BitVec::from_obj(n.into_obj())
}

impl<A: AtomSubstitution> Subst<'_, A> {
    /// `BVExpr.substM expr`.
    fn expr(&mut self, w: &Nat, e: &BVExpr) -> BVExpr {
        let key = e.as_obj().addr();
        if let Some((_, r)) = self.expr_map.get(&key) {
            return r.clone();
        }
        let r = self.expr_go(w, e);
        self.expr_map.insert(key, (e.clone(), r.clone()));
        r
    }

    /// The value of a constant expression.
    fn constant(e: &BVExpr) -> Option<Nat> {
        match e.view() {
            BVExprView::Const { val, .. } => Some(bv_val(val)),
            _ => None,
        }
    }

    /// `BVExpr.substM.go expr`.
    fn expr_go(&mut self, w: &Nat, e: &BVExpr) -> BVExpr {
        match e.view() {
            BVExprView::Var { w, idx } => match self.subst.bv_atom(w, idx) {
                Some(replacement) => self.expr(w, &replacement),
                None => e.clone(),
            },
            BVExprView::Const { .. } => e.clone(),
            BVExprView::Extract {
                w: inner,
                start,
                len,
                expr,
            } => {
                let x = self.expr(inner, expr);
                match Self::constant(&x) {
                    Some(v) => {
                        c::const_override(len.clone(), mk_bv(ev::of_nat(len, &v.shiftr(start))))
                    }
                    None => c::extract_override(inner.clone(), start.clone(), len.clone(), x),
                }
            }
            BVExprView::Bin { lhs, op, rhs, .. } => {
                let (x, y) = (self.expr(w, lhs), self.expr(w, rhs));
                match (Self::constant(&x), Self::constant(&y)) {
                    (Some(a), Some(b)) => {
                        c::const_override(w.clone(), mk_bv(ev::bin_op(op, w, &a, &b)))
                    }
                    _ => c::bin_override(w.clone(), x, op, y),
                }
            }
            BVExprView::Un { op, operand, .. } => {
                let x = self.expr(w, operand);
                match Self::constant(&x) {
                    Some(a) => c::const_override(w.clone(), mk_bv(ev::un_op(op, w, &a))),
                    None => c::un_override(w.clone(), op.clone(), x),
                }
            }
            BVExprView::Append {
                l,
                r,
                w: out,
                lhs,
                rhs,
            } => {
                let (x, y) = (self.expr(l, lhs), self.expr(r, rhs));
                match (Self::constant(&x), Self::constant(&y)) {
                    (Some(a), Some(b)) => {
                        c::const_override(out.clone(), mk_bv(a.shiftl(r).lor(&b)))
                    }
                    _ => c::append_override(l.clone(), r.clone(), out.clone(), x, y),
                }
            }
            BVExprView::Replicate {
                w: inner,
                w_prime,
                n,
                expr,
            } => {
                let x = self.expr(inner, expr);
                match Self::constant(&x) {
                    Some(a) => {
                        let mut v = Nat::small(0);
                        for _ in 0..ev::small_width(n) {
                            v = v.shiftl(inner).lor(&a);
                        }
                        c::const_override(w_prime.clone(), mk_bv(v))
                    }
                    None => c::replicate_override(inner.clone(), w_prime.clone(), n.clone(), x),
                }
            }
            BVExprView::ShiftLeft { m, n, lhs, rhs } => {
                let (x, y) = (self.expr(m, lhs), self.expr(n, rhs));
                match (Self::constant(&x), Self::constant(&y)) {
                    (Some(a), Some(b)) => c::const_override(m.clone(), mk_bv(ev::shl(m, &a, &b))),
                    _ => c::shift_left_override(m.clone(), n.clone(), x, y),
                }
            }
            BVExprView::ShiftRight { m, n, lhs, rhs } => {
                let (x, y) = (self.expr(m, lhs), self.expr(n, rhs));
                match (Self::constant(&x), Self::constant(&y)) {
                    (Some(a), Some(b)) => c::const_override(m.clone(), mk_bv(ev::shr(m, &a, &b))),
                    _ => c::shift_right_override(m.clone(), n.clone(), x, y),
                }
            }
            BVExprView::ArithShiftRight { m, n, lhs, rhs } => {
                let (x, y) = (self.expr(m, lhs), self.expr(n, rhs));
                match (Self::constant(&x), Self::constant(&y)) {
                    (Some(a), Some(b)) => c::const_override(m.clone(), mk_bv(ev::sshr(m, &a, &b))),
                    _ => c::arith_shift_right_override(m.clone(), n.clone(), x, y),
                }
            }
            BVExprView::_Phantom(never, _) => match never {},
        }
    }

    /// `BVPred.substM pred`.
    fn pred(&mut self, p: &BVPred) -> BVLogicalExpr {
        match p.view() {
            BVPredView::Bin { w, lhs, op, rhs } => {
                let (x, y) = (self.expr(w, lhs), self.expr(w, rhs));
                match (Self::constant(&x), Self::constant(&y)) {
                    (Some(a), Some(b)) => c::logical_const_override(match op {
                        BVBinPred::Eq => a == b,
                        BVBinPred::Ult => a < b,
                    }),
                    _ => c::logical_literal_override(BVPred::bin(w.clone(), x, op, y)),
                }
            }
            BVPredView::GetLsbD { w, expr, idx } => {
                let x = self.expr(w, expr);
                match Self::constant(&x) {
                    Some(a) => c::logical_const_override(test_bit(&a, idx)),
                    None => {
                        c::logical_literal_override(BVPred::get_lsb_d(w.clone(), x, idx.clone()))
                    }
                }
            }
            #[allow(unreachable_patterns)]
            _ => unreachable!("BVPred: a constructor"),
        }
    }

    /// `BVLogicalExpr.substM expr`.
    fn logical(&mut self, e: &BVLogicalExpr) -> BVLogicalExpr {
        let key = e.as_obj().addr();
        if let Some((_, r)) = self.logical_map.get(&key) {
            return r.clone();
        }
        let r = self.logical_go(e);
        self.logical_map.insert(key, (e.clone(), r.clone()));
        r
    }

    /// `BVLogicalExpr.substM.go expr`.
    fn logical_go(&mut self, e: &BVLogicalExpr) -> BVLogicalExpr {
        match e.view() {
            BVLogicalExprView::Literal { a0: p } => {
                // `.literal pred@(.getLsbD (w := 1) (.var idx) 0)`: a Boolean atom.
                if let BVPredView::GetLsbD { w, expr, idx } = p.view()
                    && *w == Nat::small(1)
                    && idx.is_zero()
                    && let BVExprView::Var { idx: atom, .. } = expr.view()
                {
                    if let Some(replacement) = self.subst.bool_atom(atom) {
                        return self.logical(&replacement);
                    }
                }
                self.pred(p)
            }
            BVLogicalExprView::Const { .. } => e.clone(),
            BVLogicalExprView::Not { a0: x } => mk_not(self.logical(x)),
            BVLogicalExprView::Gate {
                a0: g,
                a1: x,
                a2: y,
            } => {
                let x = self.logical(x);
                let y = self.logical(y);
                mk_gate(g, x, y)
            }
            BVLogicalExprView::Ite {
                a0: d,
                a1: l,
                a2: r,
            } => {
                let d = self.logical(d);
                match d.view() {
                    BVLogicalExprView::Const { a0: true } => self.logical(l),
                    BVLogicalExprView::Const { a0: false } => self.logical(r),
                    _ => {
                        let l = self.logical(l);
                        let r = self.logical(r);
                        c::logical_ite_override(d, l, r)
                    }
                }
            }
            BVLogicalExprView::_Phantom(never, _) => match never {},
        }
    }
}

/// `Substitute.mkNot x`.
fn mk_not(x: BVLogicalExpr) -> BVLogicalExpr {
    match x.view() {
        BVLogicalExprView::Const { a0 } => c::logical_const_override(!a0),
        BVLogicalExprView::Not { a0 } => a0.clone(),
        _ => c::logical_not_override(x),
    }
}

/// `Gate.eval g x y`.
fn gate_eval(g: Gate, x: bool, y: bool) -> bool {
    match g {
        Gate::And => x && y,
        Gate::Xor => x != y,
        Gate::Beq => x == y,
        Gate::Or => x || y,
    }
}

/// `Substitute.mkGate g x y`: folded when an operand is constant.
fn mk_gate(g: Gate, x: BVLogicalExpr, y: BVLogicalExpr) -> BVLogicalExpr {
    let cx = match x.view() {
        BVLogicalExprView::Const { a0 } => Some(a0),
        _ => None,
    };
    let cy = match y.view() {
        BVLogicalExprView::Const { a0 } => Some(a0),
        _ => None,
    };
    if let (Some(a), Some(b)) = (cx, cy) {
        return c::logical_const_override(gate_eval(g, a, b));
    }
    // The constant operand and the other one (`.const b, z | z, .const b`), left first.
    let (k, z) = match (cx, cy) {
        (Some(a), None) => (Some(a), y.clone()),
        (None, Some(b)) => (Some(b), x.clone()),
        _ => (None, x.clone()),
    };
    match (g, k) {
        (Gate::And, Some(false)) => c::logical_const_override(false),
        (Gate::And, Some(true)) => z,
        (Gate::Or, Some(true)) => c::logical_const_override(true),
        (Gate::Or, Some(false)) => z,
        (Gate::Xor, Some(b)) => {
            if b {
                mk_not(z)
            } else {
                z
            }
        }
        (Gate::Beq, Some(b)) => {
            if b {
                z
            } else {
                mk_not(z)
            }
        }
        _ => c::logical_gate_override(g, x, y),
    }
}

/// `BVExpr.substitute subst expr` (at width `w`).
pub fn bv_expr_substitute<A: AtomSubstitution>(subst: &A, w: &Nat, e: &BVExpr) -> BVExpr {
    Subst {
        subst,
        expr_map: HashMap::new(),
        logical_map: HashMap::new(),
    }
    .expr(w, e)
}

/// `BVLogicalExpr.substitute subst expr`.
pub fn bv_logical_expr_substitute<A: AtomSubstitution>(
    subst: &A,
    e: &BVLogicalExpr,
) -> BVLogicalExpr {
    Subst {
        subst,
        expr_map: HashMap::new(),
        logical_map: HashMap::new(),
    }
    .logical(e)
}

/// `BVLogicalExpr.substituteAll subst exprs`: one cache for all of them.
pub fn bv_logical_expr_substitute_all<A: AtomSubstitution>(
    subst: &A,
    exprs: &[BVLogicalExpr],
) -> Vec<BVLogicalExpr> {
    let mut s = Subst {
        subst,
        expr_map: HashMap::new(),
        logical_map: HashMap::new(),
    };
    exprs.iter().map(|e| s.logical(e)).collect()
}
