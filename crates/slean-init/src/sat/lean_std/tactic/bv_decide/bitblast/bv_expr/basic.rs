//! Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean, Std/Tactic/BVDecide/Bitblast/BoolExpr/Basic.lean
//! and Init/Data/BitVec/Basic.lean's `BitVec.toHex` (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0;
//! spec 002 FR29): the `toString`s bv_decide's messages print, a `BVLogicalExpr` at `BVPred`'s
//! `ToString` and what it holds, in Rust, so that no compiled `BoolExpr.toString` or
//! `BVPred.instToString` is called.

use lean_obj::Nat;
use lean_types::init::prelude::{BitVec, BitVecApi, FinApi};
use lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::{
    BoolExpr, BoolExprView, Gate,
};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBinOp, BVBinPred, BVExpr, BVExprView, BVPred, BVPredView, BVUnOp, BVUnOpView,
};

/// `Std.Tactic.BVDecide.BVLogicalExpr`.
pub type BVLogicalExpr = BoolExpr<BVPred>;

/// `Nat.toDigits 16 n` as text: lowercase hexadecimal digits, most significant first (`0` for 0).
fn hex_digits(n: &Nat) -> String {
    match n.to_u64() {
        Some(v) => format!("{v:x}"),
        None => {
            let limbs = n.limbs().expect("a big number");
            let mut s = format!("{:x}", limbs[limbs.len() - 1]);
            for l in limbs[..limbs.len() - 1].iter().rev() {
                s.push_str(&format!("{l:016x}"));
            }
            s
        }
    }
}

/// `toString (bv : BitVec w)`: `toString (repr bv)`, `"0x" ++ bv.toHex ++ "#" ++ toString w`, the
/// hexadecimal digits padded with `0`s to `(w + 3) / 4` of them.
pub fn bit_vec_to_string(w: &Nat, bv: &BitVec) -> String {
    let digits = hex_digits(bv.to_fin().val());
    // A width past 64 bits pads past any string: Lean runs out of memory building it.
    let w64 = w
        .to_u64()
        .unwrap_or_else(|| panic!("BitVec.toHex: the padding of a {w}-bit vector holds no string"));
    let pad = (w64.saturating_add(3) / 4).saturating_sub(digits.len() as u64);
    let mut s = String::with_capacity(4 + pad as usize + digits.len());
    s.push_str("0x");
    s.extend(std::iter::repeat_n('0', pad as usize));
    s.push_str(&digits);
    s.push('#');
    s.push_str(&w.to_string());
    s
}

/// `BVBinOp.toString`.
pub fn bin_op_to_string(op: BVBinOp) -> &'static str {
    match op {
        BVBinOp::And => "&&",
        BVBinOp::Or => "||",
        BVBinOp::Xor => "^",
        BVBinOp::Add => "+",
        BVBinOp::Mul => "*",
        BVBinOp::Udiv => "/ᵤ",
        BVBinOp::Umod => "%ᵤ",
    }
}

/// `BVUnOp.toString`.
pub fn un_op_to_string(op: &BVUnOp) -> String {
    match op.view() {
        BVUnOpView::Not => "~".into(),
        BVUnOpView::RotateLeft { n } => format!("rotL {n}"),
        BVUnOpView::RotateRight { n } => format!("rotR {n}"),
        BVUnOpView::ArithShiftRightConst { n } => format!(">>a {n}"),
        BVUnOpView::Reverse => "rev".into(),
        BVUnOpView::Clz => "clz".into(),
        BVUnOpView::Cpop => "cpop".into(),
        #[allow(unreachable_patterns)]
        _ => unreachable!(),
    }
}

/// `BVBinPred.toString`.
pub fn bin_pred_to_string(op: BVBinPred) -> &'static str {
    match op {
        BVBinPred::Eq => "==",
        BVBinPred::Ult => "<u",
    }
}

/// `BVExpr.toString`, appended to `out`.
fn bv_expr_into(e: &BVExpr, out: &mut String) {
    use std::fmt::Write;
    match e.view() {
        BVExprView::Var { idx, .. } => {
            let _ = write!(out, "var{idx}");
        }
        BVExprView::Const { w, val } => out.push_str(&bit_vec_to_string(w, val)),
        BVExprView::Extract {
            start, len, expr, ..
        } => {
            bv_expr_into(expr, out);
            let _ = write!(out, "[{start}, {len}]");
        }
        BVExprView::Bin { lhs, op, rhs, .. } => {
            out.push('(');
            bv_expr_into(lhs, out);
            out.push(' ');
            out.push_str(bin_op_to_string(op));
            out.push(' ');
            bv_expr_into(rhs, out);
            out.push(')');
        }
        BVExprView::Un { op, operand, .. } => {
            out.push('(');
            out.push_str(&un_op_to_string(op));
            out.push(' ');
            bv_expr_into(operand, out);
            out.push(')');
        }
        BVExprView::Append { lhs, rhs, .. } => binary(out, lhs, "++", rhs),
        BVExprView::Replicate { n, expr, .. } => {
            let _ = write!(out, "(replicate {n} ");
            bv_expr_into(expr, out);
            out.push(')');
        }
        BVExprView::ShiftLeft { lhs, rhs, .. } => binary(out, lhs, "<<", rhs),
        BVExprView::ShiftRight { lhs, rhs, .. } => binary(out, lhs, ">>", rhs),
        BVExprView::ArithShiftRight { lhs, rhs, .. } => binary(out, lhs, ">>a", rhs),
        BVExprView::_Phantom(never, _) => match never {},
    }
}

/// `({lhs} {op} {rhs})`.
fn binary(out: &mut String, lhs: &BVExpr, op: &str, rhs: &BVExpr) {
    out.push('(');
    bv_expr_into(lhs, out);
    out.push(' ');
    out.push_str(op);
    out.push(' ');
    bv_expr_into(rhs, out);
    out.push(')');
}

/// `BVExpr.toString e`.
pub fn bv_expr_to_string(e: &BVExpr) -> String {
    let mut s = String::new();
    bv_expr_into(e, &mut s);
    s
}

/// `BVPred.toString p`.
pub fn bv_pred_to_string(p: &BVPred) -> String {
    let mut s = String::new();
    match p.view() {
        BVPredView::Bin { lhs, op, rhs, .. } => {
            s.push('(');
            bv_expr_into(lhs, &mut s);
            s.push(' ');
            s.push_str(bin_pred_to_string(op));
            s.push(' ');
            bv_expr_into(rhs, &mut s);
            s.push(')');
        }
        BVPredView::GetLsbD { expr, idx, .. } => {
            bv_expr_into(expr, &mut s);
            s.push_str(&format!("[{idx}]"));
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!(),
    }
    s
}

/// `Gate.toString`.
pub fn gate_to_string(g: Gate) -> &'static str {
    match g {
        Gate::And => "&&",
        Gate::Xor => "^^",
        Gate::Beq => "==",
        Gate::Or => "||",
    }
}

/// `BoolExpr.toString e` at `BVPred`'s `ToString` (`BVLogicalExpr`'s), appended to `out`.
fn bv_logical_into(e: &BVLogicalExpr, out: &mut String) {
    match e.view() {
        BoolExprView::Literal { a0 } => out.push_str(&bv_pred_to_string(a0)),
        BoolExprView::Const { a0 } => out.push_str(if a0 { "true" } else { "false" }),
        BoolExprView::Not { a0 } => {
            out.push('!');
            bv_logical_into(a0, out);
        }
        BoolExprView::Gate { a0, a1, a2 } => {
            out.push('(');
            bv_logical_into(a1, out);
            out.push(' ');
            out.push_str(gate_to_string(a0));
            out.push(' ');
            bv_logical_into(a2, out);
            out.push(')');
        }
        BoolExprView::Ite { a0, a1, a2 } => {
            out.push_str("(if ");
            bv_logical_into(a0, out);
            out.push(' ');
            bv_logical_into(a1, out);
            out.push(' ');
            bv_logical_into(a2, out);
            out.push(')');
        }
        BoolExprView::_Phantom(never, _) => match never {},
    }
}

/// `toString e` of a `BVLogicalExpr` (`BoolExpr.toString` at `BVPred.instToString`).
pub fn bv_logical_expr_to_string(e: &BVLogicalExpr) -> String {
    let mut s = String::new();
    bv_logical_into(e, &mut s);
    s
}
