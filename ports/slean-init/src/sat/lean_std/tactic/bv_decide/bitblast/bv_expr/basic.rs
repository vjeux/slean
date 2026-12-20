//! Port of Lean v4.37.0's Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean and
//! Init/Data/BitVec/Basic.lean's `BitVec.toHex` (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0;
//! spec 002 FR29): the `toString`s bv_decide's messages print, a `BVLogicalExpr` (its own inductive
//! since v4.37, with `Gate`) and what it holds, in Rust, so that no compiled
//! `BVLogicalExpr.toString` or `BVPred.instToString` is called; and `BVLogicalExpr`'s `Hashable`
//! (its computed `hashCode`) and `DecidableEq` (`decEq`).

use lean_obj::Nat;
use lean_obj::Value;
use lean_types::init::prelude::{BitVec, BitVecApi, FinApi};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBinOp, BVBinPred, BVBit, BVBitApi, BVExpr, BVExprView, BVLogicalExpr, BVLogicalExprApi,
    BVLogicalExprView, BVPred, BVPredView, BVUnOp, BVUnOpView, Gate, PackedBitVec, PackedBitVecApi,
};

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

/// `BVLogicalExpr.toString e`, appended to `out`.
fn bv_logical_into(e: &BVLogicalExpr, out: &mut String) {
    match e.view() {
        BVLogicalExprView::Literal { a0 } => out.push_str(&bv_pred_to_string(a0)),
        BVLogicalExprView::Const { a0 } => out.push_str(if a0 { "true" } else { "false" }),
        BVLogicalExprView::Not { a0 } => {
            out.push('!');
            bv_logical_into(a0, out);
        }
        BVLogicalExprView::Gate { a0, a1, a2 } => {
            out.push('(');
            bv_logical_into(a1, out);
            out.push(' ');
            out.push_str(gate_to_string(a0));
            out.push(' ');
            bv_logical_into(a2, out);
            out.push(')');
        }
        BVLogicalExprView::Ite { a0, a1, a2 } => {
            out.push_str("(if ");
            bv_logical_into(a0, out);
            out.push(' ');
            bv_logical_into(a1, out);
            out.push(' ');
            bv_logical_into(a2, out);
            out.push(')');
        }
    }
}

/// `BVLogicalExpr.toString e`.
pub fn bv_logical_expr_to_string(e: &BVLogicalExpr) -> String {
    let mut s = String::new();
    bv_logical_into(e, &mut s);
    s
}

// ----- `BVLogicalExpr`'s `Hashable` (its computed `hashCode`) and `DecidableEq` (`decEq`), and
// `BVPred`'s derived `DecidableEq` that `decEq` compares literals with.

/// `BVPred`'s derived `DecidableEq`: the same constructor, width and fields, its expressions by
/// `BVExpr.decEq`.
pub fn bv_pred_eq(l: &BVPred, r: &BVPred) -> bool {
    use super::circuit::r#impl::pred::bv_expr_eq;
    match (l.view(), r.view()) {
        (
            BVPredView::Bin {
                w: lw,
                lhs: ll,
                op: lop,
                rhs: lr,
            },
            BVPredView::Bin {
                w: rw,
                lhs: rl,
                op: rop,
                rhs: rr,
            },
        ) => {
            lw == rw
                && bv_expr_eq(ll.obj(), rl.obj())
                && (lop as u8) == (rop as u8)
                && bv_expr_eq(lr.obj(), rr.obj())
        }
        (
            BVPredView::GetLsbD {
                w: lw,
                expr: le,
                idx: li,
            },
            BVPredView::GetLsbD {
                w: rw,
                expr: re,
                idx: ri,
            },
        ) => lw == rw && bv_expr_eq(le.obj(), re.obj()) && li == ri,
        _ => false,
    }
}

/// `BVLogicalExpr.decEq l r`: pointer-equal expressions are equal (`withPtrEq`), ones whose
/// `hashCode`s differ are not, else the same constructor and fields, the operands by `decEq`
/// again (a stack of pairs: an expression nests as deep as the heap holds).
pub fn bv_logical_expr_eq(l: &BVLogicalExpr, r: &BVLogicalExpr) -> bool {
    let mut stack = vec![(l.clone(), r.clone())];
    while let Some((l, r)) = stack.pop() {
        if l.obj().addr() == r.obj().addr() {
            continue;
        }
        if l.hash_code() != r.hash_code() {
            return false;
        }
        match (l.view(), r.view()) {
            (BVLogicalExprView::Literal { a0: lp }, BVLogicalExprView::Literal { a0: rp }) => {
                if !bv_pred_eq(lp, rp) {
                    return false;
                }
            }
            (BVLogicalExprView::Const { a0: lb }, BVLogicalExprView::Const { a0: rb }) => {
                if lb != rb {
                    return false;
                }
            }
            (BVLogicalExprView::Not { a0: lx }, BVLogicalExprView::Not { a0: rx }) => {
                stack.push((lx.clone(), rx.clone()));
            }
            (
                BVLogicalExprView::Gate {
                    a0: lg,
                    a1: lx,
                    a2: ly,
                },
                BVLogicalExprView::Gate {
                    a0: rg,
                    a1: rx,
                    a2: ry,
                },
            ) => {
                if (lg as u8) != (rg as u8) {
                    return false;
                }
                stack.push((ly.clone(), ry.clone()));
                stack.push((lx.clone(), rx.clone()));
            }
            (
                BVLogicalExprView::Ite {
                    a0: ld,
                    a1: ll,
                    a2: lr,
                },
                BVLogicalExprView::Ite {
                    a0: rd,
                    a1: rl,
                    a2: rr,
                },
            ) => {
                stack.push((lr.clone(), rr.clone()));
                stack.push((ll.clone(), rl.clone()));
                stack.push((ld.clone(), rd.clone()));
            }
            _ => return false,
        }
    }
    true
}

// ----- `BVBit`'s and `PackedBitVec`'s derived instances (`deriving Hashable, DecidableEq`,
// Lean/Elab/Deriving/Hashable.lean and DecEq.lean), and `BitVec.hash`.

/// `BitVec.hash bv` at width `n` (Init/Data/BitVec/Basic.lean): the value's low 64 bits while the
/// width is at most 64, else `mixHash (low 64 bits) (hash ((bv >>> 64).setWidth (n - 64)))`.
pub fn bit_vec_hash(n: &Nat, bv: &BitVec) -> u64 {
    let val = bv.to_fin().val();
    let limbs: &[u64] = match val.limbs() {
        Some(l) => l,
        None => &[],
    };
    let small = val.to_u64();
    let word = |i: u64| -> u64 {
        match small {
            Some(v) => {
                if i == 0 {
                    v
                } else {
                    0
                }
            }
            None => limbs.get(i as usize).copied().unwrap_or(0),
        }
    };
    // The width in 64-bit words, the last one taken whole (`n ≤ 64`); a width past 64 bits of
    // words recurses past any stack, as Lean's does.
    let n = n
        .to_u64()
        .unwrap_or_else(|| panic!("BitVec.hash: a {n}-bit vector recurses past any stack"));
    let words = n.div_ceil(64).max(1);
    let mut h = word(words - 1);
    for i in (0..words - 1).rev() {
        h = lean_types::hash_eq::mix_hash(word(i), h);
    }
    h
}

/// `hash (n : Nat)`: `UInt64.ofNat n`, the low 64 bits.
fn nat_hash(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// `BVBit`'s derived `hash`: `mixHash` from its constructor's index, 0, over `var`, `w` and `idx`
/// (a `Fin w`: its value), in order.
pub fn bv_bit_hash(b: &BVBit) -> u64 {
    use lean_types::hash_eq::mix_hash;
    let h = mix_hash(0, nat_hash(b.var()));
    let h = mix_hash(h, nat_hash(b.w()));
    mix_hash(h, nat_hash(b.idx().val()))
}

/// `BVBit`'s derived `DecidableEq`: `var`, `w` and `idx` equal.
pub fn bv_bit_eq(a: &BVBit, b: &BVBit) -> bool {
    a.var() == b.var() && a.w() == b.w() && a.idx().val() == b.idx().val()
}

/// `instance : ToString BVBit`: `x{var}[{idx}]`.
pub fn bv_bit_to_string(b: &BVBit) -> String {
    format!("x{}[{}]", b.var(), b.idx().val())
}

/// `instDecidableEqBVBit` as the closure compiled code passes (`_boxed`: two owned bits, a boxed
/// `Bool`).
pub fn inst_decidable_eq_bv_bit() -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn(2, |args| {
        let (a, b) = (BVBit::cast_ref(&args[0]), BVBit::cast_ref(&args[1]));
        lean_obj::Obj::boxed(bv_bit_eq(a, b) as usize)
    })
}

/// `instHashableBVBit`: `Hashable BVBit`, its one method, a closure returning the boxed `UInt64`.
pub fn inst_hashable_bv_bit() -> lean_obj::Obj {
    use lean_obj::ffi::IntoBoxed;
    lean_obj::Value::into_obj(lean_obj::closure::Closure::from_fn(1, |args| {
        bv_bit_hash(BVBit::cast_ref(&args[0])).into_boxed()
    }))
}

/// `instToStringBVBit`: `ToString BVBit`, its one method, a closure returning the string.
pub fn inst_to_string_bv_bit() -> lean_obj::Obj {
    lean_obj::Value::into_obj(lean_obj::closure::Closure::from_fn(1, |args| {
        lean_obj::Value::into_obj(lean_obj::LString::new(&bv_bit_to_string(BVBit::cast_ref(
            &args[0],
        ))))
    }))
}

/// `PackedBitVec`'s derived `hash`: `mixHash` from 0 over `w`, then `bv` (`BitVec.hash` at `w`).
pub fn packed_bit_vec_hash(p: &PackedBitVec) -> u64 {
    use lean_types::hash_eq::mix_hash;
    mix_hash(mix_hash(0, nat_hash(p.w())), bit_vec_hash(p.w(), p.bv()))
}

/// `PackedBitVec`'s derived `DecidableEq`: the widths equal, then the values.
pub fn packed_bit_vec_eq(a: &PackedBitVec, b: &PackedBitVec) -> bool {
    a.w() == b.w() && a.bv().to_fin().val() == b.bv().to_fin().val()
}

// The declarations compiled code calls, exported (ports.txt): the module is swapped (IR's
// `BVExpr` constructors are Rust), so its functions are defined here.

/// `BVBinOp.toString`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVBinOp.toString", boxed, repr(x0 = u8))]
pub fn to_string_bv_bin_op(op: BVBinOp) -> lean_obj::LString {
    lean_obj::LString::new(bin_op_to_string(op))
}

/// `BVBinPred.toString`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVBinPred.toString", boxed, repr(x0 = u8))]
pub fn to_string_bv_bin_pred(op: BVBinPred) -> lean_obj::LString {
    lean_obj::LString::new(bin_pred_to_string(op))
}

/// `BVUnOp.toString`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVUnOp.toString", boxed)]
pub fn to_string_bv_un_op(op: &BVUnOp) -> lean_obj::LString {
    lean_obj::LString::new(&un_op_to_string(op))
}

/// `BVPred.toString`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVPred.toString")]
pub fn to_string_bv_pred(p: BVPred) -> lean_obj::LString {
    lean_obj::LString::new(&bv_pred_to_string(&p))
}

/// `BVLogicalExpr.toString`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.toString")]
pub fn to_string_bv_logical_expr(e: BVLogicalExpr) -> lean_obj::LString {
    lean_obj::LString::new(&bv_logical_expr_to_string(&e))
}

/// `BVLogicalExpr.decEq l r`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.decEq", boxed)]
pub fn dec_eq_bv_logical_expr(l: &BVLogicalExpr, r: &BVLogicalExpr) -> bool {
    bv_logical_expr_eq(l, r)
}

/// `BVLogicalExpr.false`: `.const false`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.BVLogicalExpr.false",
    module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic"
)]
pub fn bv_logical_expr_false() -> BVLogicalExpr {
    BVLogicalExpr::r#const(false)
}

/// `BVLogicalExpr.true`: `.const true`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.BVLogicalExpr.true",
    module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic"
)]
pub fn bv_logical_expr_true() -> BVLogicalExpr {
    BVLogicalExpr::r#const(true)
}

/// `BVLogicalExpr.and lhs rhs`: `.gate .and lhs rhs`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.and")]
pub fn bv_logical_expr_and(lhs: BVLogicalExpr, rhs: BVLogicalExpr) -> BVLogicalExpr {
    BVLogicalExpr::gate(Gate::And, lhs, rhs)
}

/// `BVLogicalExpr.xor lhs rhs`: `.gate .xor lhs rhs`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.xor")]
pub fn bv_logical_expr_xor(lhs: BVLogicalExpr, rhs: BVLogicalExpr) -> BVLogicalExpr {
    BVLogicalExpr::gate(Gate::Xor, lhs, rhs)
}

/// `BVLogicalExpr.beq lhs rhs`: `.gate .beq lhs rhs`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.beq")]
pub fn bv_logical_expr_beq(lhs: BVLogicalExpr, rhs: BVLogicalExpr) -> BVLogicalExpr {
    BVLogicalExpr::gate(Gate::Beq, lhs, rhs)
}

/// `BVLogicalExpr.or lhs rhs`: `.gate .or lhs rhs`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.or")]
pub fn bv_logical_expr_or(lhs: BVLogicalExpr, rhs: BVLogicalExpr) -> BVLogicalExpr {
    BVLogicalExpr::gate(Gate::Or, lhs, rhs)
}

/// `BVPred.eq lhs rhs`: `.bin lhs .eq rhs` (at width `w`).
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVPred.eq")]
pub fn bv_pred_mk_eq(w: Nat, lhs: BVExpr, rhs: BVExpr) -> BVPred {
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPredApi;
    BVPred::bin(w, lhs, BVBinPred::Eq, rhs)
}

/// `BVPred.ult lhs rhs`: `.bin lhs .ult rhs` (at width `w`).
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVPred.ult")]
pub fn bv_pred_mk_ult(w: Nat, lhs: BVExpr, rhs: BVExpr) -> BVPred {
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPredApi;
    BVPred::bin(w, lhs, BVBinPred::Ult, rhs)
}

/// `instToStringBVBit`'s `toString` (`instToStringBVBit._lam_0`): `x{var}[{idx}]`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.instToStringBVBit._lam_0", boxed)]
pub fn inst_to_string_bv_bit_lam_0(b: &lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::LString::new(&bv_bit_to_string(BVBit::cast_ref(b))).into_obj()
}

/// `BVLogicalExpr`'s derived `Inhabited` (`.const false`), whose functions lean-types leaves out:
/// constants, built on first use and kept persistent.
pub mod logical_inhabited {
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.instInhabitedBVLogicalExpr.default", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_instinhabitedbvlogicalexpr_default "Std.Tactic.BVDecide.instInhabitedBVLogicalExpr.default" = {
        lean_obj::Value::into_obj(super::bv_logical_expr_false())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.instInhabitedBVLogicalExpr", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_instinhabitedbvlogicalexpr "Std.Tactic.BVDecide.instInhabitedBVLogicalExpr" = { c_l_std_tactic_bvdecide_instinhabitedbvlogicalexpr_default() } }
}

/// `BVLogicalExpr.instHashable._lam_0 e`: the cached hash (the computed field `hashCode`).
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.instHashable._lam_0", boxed)]
pub fn bv_logical_expr_hash(e: &BVLogicalExpr) -> u64 {
    e.hash_code()
}

/// `instHashableGate.hash g` (derived): the constructor's index.
#[lean_obj::lean_export("Std.Tactic.BVDecide.instHashableGate.hash", boxed, repr(x0 = u8))]
pub fn hash_gate(g: Gate) -> u64 {
    lean_types::derive::Hashable::hash(&g)
}

lean_obj::import! {
    /// `BVLogicalExpr.instHashable._lam_0`, as the instance holds it.
    pap fn bv_logical_expr_hash_pap() -> lean_obj::closure::Closure =
        "l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed" / 1;
    /// `BVLogicalExpr.toString`, as `instToString` holds it.
    pap fn bv_logical_expr_to_string_pap() -> lean_obj::closure::Closure =
        "l_Std_Tactic_BVDecide_BVLogicalExpr_toString" / 1;
    /// `instHashableGate.hash`, as the instance holds it.
    pap fn hash_gate_pap() -> lean_obj::closure::Closure =
        "l_Std_Tactic_BVDecide_instHashableGate_hash___boxed" / 1;
}

/// The instances v4.37 compiles to static closures: `BVLogicalExpr`'s `Hashable` and `ToString`
/// and `Gate`'s `Hashable`.
pub mod static_instances {
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.instHashable", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_bvlogicalexpr_insthashable "Std.Tactic.BVDecide.BVLogicalExpr.instHashable" = {
        lean_obj::Value::into_obj(super::bv_logical_expr_hash_pap())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.instToString", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_bvlogicalexpr_insttostring "Std.Tactic.BVDecide.BVLogicalExpr.instToString" = {
        lean_obj::Value::into_obj(super::bv_logical_expr_to_string_pap())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.instHashableGate", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_insthashablegate "Std.Tactic.BVDecide.instHashableGate" = {
        lean_obj::Value::into_obj(super::hash_gate_pap())
    } }
}
