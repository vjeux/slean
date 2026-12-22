//! Std/Tactic/BVDecide/Bitblast/EfficientEval.lean (Copyright (c) 2026 Lean FRO, LLC, Apache 2.0;
//! spec 002 FR29), with the semantics it evaluates (`BVBinOp.eval`, `BVUnOp.eval`,
//! `BVBinPred.eval`, `Gate.eval` from Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean and
//! BoolExpr/Basic.lean, the `BitVec` operations of Init/Data/BitVec/Basic.lean): CEGAR's evaluation
//! of an expression under a counterexample's assignment, in Rust, so that no compiled
//! `evalEfficient` is called.
//!
//! A bitvector of width `w` is its value, a `Nat` below `2^w`. The evaluation memoizes each
//! expression object (Lean's memoizes structurally equal ones, `Cache.Key`: the values are the same,
//! only the work differs).

use super::bv_expr::basic::BVLogicalExpr;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{BitVecApi, FinApi};
use lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::{BoolExprView, Gate};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBinOp, BVBinPred, BVExpr, BVExprView, BVPred, BVPredView, BVUnOp, BVUnOpView, PackedBitVec,
    PackedBitVecApi,
};
use std::collections::HashMap;

fn nat(v: u64) -> Nat {
    Nat::from_u64(v)
}

/// `2^w`.
fn pow2(w: &Nat) -> Nat {
    nat(1).shiftl(w)
}

/// `BitVec.ofNat w x`: `x % 2^w`.
fn of_nat(w: &Nat, x: &Nat) -> Nat {
    x.modulo(&pow2(w))
}

/// `x <<< s` at width `w` (0 once `s` reaches `w`, without building `2^s`).
fn shl(w: &Nat, x: &Nat, s: &Nat) -> Nat {
    if s >= w {
        nat(0)
    } else {
        of_nat(w, &x.shiftl(s))
    }
}

/// `x >>> s` (0 once `s` reaches `w`).
fn shr(w: &Nat, x: &Nat, s: &Nat) -> Nat {
    if s >= w { nat(0) } else { x.shiftr(s) }
}

/// `x.getLsbD i`: bit `i` of the value.
fn test_bit(x: &Nat, i: &Nat) -> bool {
    !x.shiftr(i).land(&nat(1)).is_zero()
}

/// `x.msb` at width `w`: bit `w - 1` (false at width 0).
fn msb(w: &Nat, x: &Nat) -> bool {
    !w.is_zero() && test_bit(x, &w.sub(&nat(1)))
}

/// `~~~x` at width `w`: `2^w - 1 - x`.
fn not(w: &Nat, x: &Nat) -> Nat {
    pow2(w).sub(&nat(1)).sub(x)
}

/// `BitVec.sshiftRight x s`: `.ofInt w (x.toInt >>> s)`, the sign bit copied in.
fn sshr(w: &Nat, x: &Nat, s: &Nat) -> Nat {
    if msb(w, x) {
        // `x.toInt = x - 2^w < 0`: its floor shift is `~~~((~~~x) >>> s)`.
        not(w, &shr(w, &not(w, x), s))
    } else {
        shr(w, x, s)
    }
}

/// The value's width in bits, as `Nat`: `Nat.log2 x + 1` (0 for 0).
fn bit_len(x: &Nat) -> u64 {
    match x.to_u64() {
        Some(v) => 64 - v.leading_zeros() as u64,
        None => {
            let l = x.limbs().expect("a big number");
            64 * (l.len() as u64 - 1) + 64 - l[l.len() - 1].leading_zeros() as u64
        }
    }
}

/// `BitVec.rotateLeft x n` at width `w`: `x <<< r ||| x >>> (w - r)`, `r = n % w`.
fn rotate_left(w: &Nat, x: &Nat, n: &Nat) -> Nat {
    if w.is_zero() {
        return nat(0);
    }
    let r = n.modulo(w);
    shl(w, x, &r).lor(&shr(w, x, &w.sub(&r)))
}

/// `BitVec.rotateRight x n` at width `w`: `x >>> r ||| x <<< (w - r)`, `r = n % w`.
fn rotate_right(w: &Nat, x: &Nat, n: &Nat) -> Nat {
    if w.is_zero() {
        return nat(0);
    }
    let r = n.modulo(w);
    shr(w, x, &r).lor(&shl(w, x, &w.sub(&r)))
}

/// The widths the bit-at-a-time operations walk (`reverse`, `clz`, `cpop`): a width past 64 bits
/// is past any value's bits a machine holds.
fn small_width(w: &Nat) -> u64 {
    w.to_u64()
        .unwrap_or_else(|| panic!("evalEfficient: a {w}-bit vector walked bit by bit"))
}

/// `BitVec.reverse x` at width `w`: bit `i` to bit `w - 1 - i`.
fn reverse(w: &Nat, x: &Nat) -> Nat {
    let w = small_width(w);
    let mut r = nat(0);
    let one = nat(1);
    for i in 0..bit_len(x).min(w) {
        if test_bit(x, &nat(i)) {
            r = r.lor(&one.shiftl(&nat(w - 1 - i)));
        }
    }
    r
}

/// `BitVec.clz x` at width `w` (`clzAuxRec x (w - 1)`): `w - 1 - n` for the highest set bit `n`
/// below `w`, else `w`, as a `BitVec w`.
fn clz(w: &Nat, x: &Nat) -> Nat {
    let len = bit_len(x);
    if len == 0 {
        return of_nat(w, w);
    }
    // `x < 2^w`, so its highest set bit is below `w`.
    of_nat(w, &w.sub(&nat(len)))
}

/// `BitVec.cpop x` at width `w`: the number of set bits below `w`, as a `BitVec w`.
fn cpop(w: &Nat, x: &Nat) -> Nat {
    let count: u64 = match x.to_u64() {
        Some(v) => v.count_ones() as u64,
        None => x
            .limbs()
            .expect("a big number")
            .iter()
            .map(|l| l.count_ones() as u64)
            .sum(),
    };
    of_nat(w, &nat(count))
}

/// `BVBinOp.eval op x y` at width `w`.
fn bin_op(op: BVBinOp, w: &Nat, x: &Nat, y: &Nat) -> Nat {
    match op {
        BVBinOp::And => x.land(y),
        BVBinOp::Or => x.lor(y),
        BVBinOp::Xor => x.lxor(y),
        BVBinOp::Add => of_nat(w, &x.add(y)),
        BVBinOp::Mul => of_nat(w, &x.mul(y)),
        // `Nat` division by 0 is 0, and `n % 0 = n`: `BitVec.udiv`'s and `umod`'s.
        BVBinOp::Udiv => x.div(y),
        BVBinOp::Umod => x.modulo(y),
    }
}

/// `BVUnOp.eval op x` at width `w`.
fn un_op(op: &BVUnOp, w: &Nat, x: &Nat) -> Nat {
    match op.view() {
        BVUnOpView::Not => not(w, x),
        BVUnOpView::RotateLeft { n } => rotate_left(w, x, n),
        BVUnOpView::RotateRight { n } => rotate_right(w, x, n),
        BVUnOpView::ArithShiftRightConst { n } => sshr(w, x, n),
        BVUnOpView::Reverse => reverse(w, x),
        BVUnOpView::Clz => clz(w, x),
        BVUnOpView::Cpop => cpop(w, x),
        #[allow(unreachable_patterns)]
        _ => unreachable!(),
    }
}

/// The evaluation state: the assignment (`Nat → PackedBitVec`) and the values computed.
struct Eval {
    assign: Closure,
    memo: HashMap<usize, Nat>,
}

impl Eval {
    /// `BVExpr.evalEfficientM e` at width `w`: memoized per object.
    fn bv(&mut self, w: &Nat, e: &BVExpr) -> Nat {
        let key = e.as_obj().addr();
        if let Some(v) = self.memo.get(&key) {
            return v.clone();
        }
        let v = self.go(w, e);
        self.memo.insert(key, v.clone());
        v
    }

    /// `evalEfficientM.go`.
    fn go(&mut self, w: &Nat, e: &BVExpr) -> Nat {
        match e.view() {
            BVExprView::Var { idx, .. } => {
                let packed = PackedBitVec::from_obj(self.assign.apply1(idx.clone().into_obj()));
                let bv = packed.bv().to_fin().val().clone();
                // A well-formed expression's variable has its width; else `truncate w`.
                if packed.w() == w { bv } else { of_nat(w, &bv) }
            }
            BVExprView::Const { val, .. } => val.to_fin().val().clone(),
            BVExprView::Extract {
                w: inner,
                start,
                len,
                expr,
            } => {
                let x = self.bv(inner, expr);
                of_nat(len, &x.shiftr(start))
            }
            BVExprView::Bin { lhs, op, rhs, .. } => {
                let x = self.bv(w, lhs);
                let y = self.bv(w, rhs);
                bin_op(op, w, &x, &y)
            }
            BVExprView::Un { op, operand, .. } => {
                let x = self.bv(w, operand);
                un_op(op, w, &x)
            }
            BVExprView::Append { l, r, lhs, rhs, .. } => {
                let x = self.bv(l, lhs);
                let y = self.bv(r, rhs);
                x.shiftl(r).lor(&y)
            }
            BVExprView::Replicate {
                w: inner, n, expr, ..
            } => {
                let x = self.bv(inner, expr);
                // `x ++ replicate n' x`: the copies side by side.
                let copies = small_width(n);
                let mut v = nat(0);
                for _ in 0..copies {
                    v = v.shiftl(inner).lor(&x);
                }
                v
            }
            BVExprView::ShiftLeft { m, n, lhs, rhs } => {
                let x = self.bv(m, lhs);
                let s = self.bv(n, rhs);
                shl(m, &x, &s)
            }
            BVExprView::ShiftRight { m, n, lhs, rhs } => {
                let x = self.bv(m, lhs);
                let s = self.bv(n, rhs);
                shr(m, &x, &s)
            }
            BVExprView::ArithShiftRight { m, n, lhs, rhs } => {
                let x = self.bv(m, lhs);
                let s = self.bv(n, rhs);
                sshr(m, &x, &s)
            }
            BVExprView::_Phantom(never, _) => match never {},
        }
    }

    /// `BVPred.evalEfficientM p`.
    fn pred(&mut self, p: &BVPred) -> bool {
        match p.view() {
            BVPredView::Bin { w, lhs, op, rhs } => {
                let x = self.bv(w, lhs);
                let y = self.bv(w, rhs);
                match op {
                    BVBinPred::Eq => x == y,
                    BVBinPred::Ult => x < y,
                }
            }
            BVPredView::GetLsbD { w, expr, idx } => {
                let x = self.bv(w, expr);
                test_bit(&x, idx)
            }
            #[allow(unreachable_patterns)]
            _ => unreachable!(),
        }
    }

    /// `BVLogicalExpr.evalEfficientM e`.
    fn logical(&mut self, e: &BVLogicalExpr) -> bool {
        match e.view() {
            BoolExprView::Literal { a0 } => self.pred(a0),
            BoolExprView::Const { a0 } => a0,
            BoolExprView::Not { a0 } => !self.logical(a0),
            BoolExprView::Gate { a0, a1, a2 } => {
                let x = self.logical(a1);
                let y = self.logical(a2);
                match a0 {
                    Gate::And => x && y,
                    Gate::Xor => x ^ y,
                    Gate::Beq => x == y,
                    Gate::Or => x || y,
                }
            }
            BoolExprView::Ite { a0, a1, a2 } => {
                if self.logical(a0) {
                    self.logical(a1)
                } else {
                    self.logical(a2)
                }
            }
            BoolExprView::_Phantom(never, _) => match never {},
        }
    }
}

/// `BVExpr.evalEfficient assign e` at width `w`: its value.
pub fn bv_expr_eval_efficient(w: &Nat, assign: Obj, e: &BVExpr) -> Nat {
    let mut ev = Eval {
        assign: Closure::from_obj(assign),
        memo: HashMap::new(),
    };
    ev.bv(w, e)
}

/// `BVLogicalExpr.evalEfficient assign e`.
pub fn bv_logical_eval_efficient(assign: Obj, e: &BVLogicalExpr) -> bool {
    let mut ev = Eval {
        assign: Closure::from_obj(assign),
        memo: HashMap::new(),
    };
    ev.logical(e)
}
