//! `Std.Tactic.BVDecide.BVExpr`'s and `BVLogicalExpr`'s constructors with their computed field
//! `hashCode` (Lean v4.37.0's Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean, Copyright Lean FRO,
//! LLC, Apache 2.0): the `_override`s Lean's compiler makes, built in place as they are (spec 002
//! FR29, the all-Rust link's computed fields).
//!
//! Each constructor object holds its index arguments and children as object fields, then the
//! `hashCode` word at scalar offset 0; `bin`'s operator byte follows it at offset 8. A child's
//! `hashCode` is that word, whatever the child's constructor.

use lean_obj::{Nat, Obj, Value as _};
use lean_types::init::prelude::BitVec;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBinOp, BVExpr, BVLogicalExpr, BVLogicalExprApi as _, BVPred, BVUnOp, Gate,
};

/// The constructed object as the `BVExpr` view the exports take.
fn view(o: Obj) -> BVExpr {
    BVExpr::from_obj(o)
}

/// `hashCode`'s mixing (`mixHash`, `lean_uint64_mix_hash`).
fn mix(a: u64, b: u64) -> u64 {
    lean_types::hash_eq::mix_hash(a, b)
}

/// `UInt64.ofNat n` (`lean_uint64_of_nat`): `n`'s low 64 bits.
fn low_u64(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// A child expression's `hashCode`: the word at scalar offset 0 of its constructor object.
fn hash_code(e: &Obj) -> u64 {
    e.ctor().expect("a BVExpr constructor").u64(0)
}

/// `BitVec.hash (bv : BitVec n)` (Init/Data/BitVec/Basic.lean): the value's low 64 bits when
/// `n ≤ 64`, else those mixed with the hash of the value shifted right by 64 at width `n - 64`.
fn bit_vec_hash(n: &Nat, v: &Nat) -> u64 {
    let w64 = Nat::small(64);
    if n.cmp(&w64) != std::cmp::Ordering::Greater {
        return low_u64(v);
    }
    mix(low_u64(v), bit_vec_hash(&n.sub(&w64), &v.shiftr(&w64)))
}

/// `instHashableBVUnOp.hash` (derived): the constructor's index, mixed with its `Nat` argument
/// for `rotateLeft`, `rotateRight` and `arithShiftRightConst`.
fn bv_un_op_hash(op: &Obj) -> u64 {
    match op.ctor() {
        Some(c) => {
            let tag = u64::from(c.tag());
            match tag {
                1..=3 => mix(tag, low_u64(&Nat::from_obj(c.field(0).clone()))),
                _ => tag,
            }
        }
        None => op.unbox().expect("a BVUnOp") as u64,
    }
}

/// `BVExpr.var._override w idx`: `mixHash 5 (mixHash (hash w) (hash idx))`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.var._override")]
pub fn var_override(w: Nat, idx: Nat) -> BVExpr {
    let h = mix(5, mix(low_u64(&w), low_u64(&idx)));
    view(
        Obj::new_ctor(0, [w.into_obj(), idx.into_obj()], 8)
            .u64(0, h)
            .finish(),
    )
}

/// `BVExpr.const._override w val`: `mixHash 7 (mixHash (hash w) (hash val))`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.const._override")]
pub fn const_override(w: Nat, val: BitVec) -> BVExpr {
    let val = Nat::from_obj(val.into_obj());
    let h = mix(7, mix(low_u64(&w), bit_vec_hash(&w, &val)));
    view(
        Obj::new_ctor(1, [w.into_obj(), val.into_obj()], 8)
            .u64(0, h)
            .finish(),
    )
}

/// `BVExpr.extract._override w start len expr` (a `BVExpr len`):
/// `mixHash 11 (mixHash (hash start) (mixHash (hash len) expr.hashCode))`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.extract._override")]
pub fn extract_override(w: Nat, start: Nat, len: Nat, expr: BVExpr) -> BVExpr {
    let expr = expr.into_obj();
    let h = mix(
        11,
        mix(low_u64(&start), mix(low_u64(&len), hash_code(&expr))),
    );
    view(
        Obj::new_ctor(2, [w.into_obj(), start.into_obj(), len.into_obj(), expr], 8)
            .u64(0, h)
            .finish(),
    )
}

/// `BVExpr.bin._override w lhs op rhs`:
/// `mixHash 13 (mixHash (hash w) (mixHash lhs.hashCode (mixHash (hash op) rhs.hashCode)))`, the
/// operator's hash its index.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.bin._override", boxed, repr(x2 = u8))]
pub fn bin_override(w: Nat, lhs: BVExpr, op: BVBinOp, rhs: BVExpr) -> BVExpr {
    let (lhs, op, rhs) = (lhs.into_obj(), op as u8, rhs.into_obj());
    let h = mix(
        13,
        mix(
            low_u64(&w),
            mix(hash_code(&lhs), mix(u64::from(op), hash_code(&rhs))),
        ),
    );
    view(
        Obj::new_ctor(3, [w.into_obj(), lhs, rhs], 9)
            .u64(0, h)
            .u8(8, op)
            .finish(),
    )
}

/// `BVExpr.un._override w op operand`:
/// `mixHash 17 (mixHash (hash w) (mixHash (hash op) operand.hashCode))`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.un._override")]
pub fn un_override(w: Nat, op: BVUnOp, operand: BVExpr) -> BVExpr {
    let (op, operand) = (op.into_obj(), operand.into_obj());
    let h = mix(
        17,
        mix(low_u64(&w), mix(bv_un_op_hash(&op), hash_code(&operand))),
    );
    view(
        Obj::new_ctor(4, [w.into_obj(), op, operand], 8)
            .u64(0, h)
            .finish(),
    )
}

/// `BVExpr.append._override l r w lhs rhs _`:
/// `mixHash 19 (mixHash (hash w) (mixHash lhs.hashCode rhs.hashCode))`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.append._override", erased = [5], red_arg(x0, x1, x2, x3, x4))]
pub fn append_override(l: Nat, r: Nat, w: Nat, lhs: BVExpr, rhs: BVExpr) -> BVExpr {
    let (lhs, rhs) = (lhs.into_obj(), rhs.into_obj());
    let h = mix(19, mix(low_u64(&w), mix(hash_code(&lhs), hash_code(&rhs))));
    view(
        Obj::new_ctor(5, [l.into_obj(), r.into_obj(), w.into_obj(), lhs, rhs], 8)
            .u64(0, h)
            .finish(),
    )
}

/// `BVExpr.replicate._override w w' n expr _` (a `BVExpr w'`):
/// `mixHash 23 (mixHash (hash w') (mixHash (hash n) expr.hashCode))`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.replicate._override", erased = [4], red_arg(x0, x1, x2, x3))]
pub fn replicate_override(w: Nat, w2: Nat, n: Nat, expr: BVExpr) -> BVExpr {
    let expr = expr.into_obj();
    let h = mix(23, mix(low_u64(&w2), mix(low_u64(&n), hash_code(&expr))));
    view(
        Obj::new_ctor(6, [w.into_obj(), w2.into_obj(), n.into_obj(), expr], 8)
            .u64(0, h)
            .finish(),
    )
}

/// The shifts (`shiftLeft` 29, `shiftRight` 31, `arithShiftRight` 37) of a `BVExpr m` by a
/// `BVExpr n`: `mixHash seed (mixHash (hash m) (mixHash lhs.hashCode rhs.hashCode))`.
fn shift(tag: u8, seed: u64, m: Nat, n: Nat, lhs: BVExpr, rhs: BVExpr) -> BVExpr {
    let (lhs, rhs) = (lhs.into_obj(), rhs.into_obj());
    let h = mix(
        seed,
        mix(low_u64(&m), mix(hash_code(&lhs), hash_code(&rhs))),
    );
    view(
        Obj::new_ctor(tag, [m.into_obj(), n.into_obj(), lhs, rhs], 8)
            .u64(0, h)
            .finish(),
    )
}

/// `BVExpr.shiftLeft._override m n lhs rhs`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.shiftLeft._override")]
pub fn shift_left_override(m: Nat, n: Nat, lhs: BVExpr, rhs: BVExpr) -> BVExpr {
    shift(7, 29, m, n, lhs, rhs)
}

/// `BVExpr.shiftRight._override m n lhs rhs`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.shiftRight._override")]
pub fn shift_right_override(m: Nat, n: Nat, lhs: BVExpr, rhs: BVExpr) -> BVExpr {
    shift(8, 31, m, n, lhs, rhs)
}

/// `BVExpr.arithShiftRight._override m n lhs rhs`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVExpr.arithShiftRight._override")]
pub fn arith_shift_right_override(m: Nat, n: Nat, lhs: BVExpr, rhs: BVExpr) -> BVExpr {
    shift(9, 37, m, n, lhs, rhs)
}

// ----- `Std.Tactic.BVDecide.BVLogicalExpr`'s constructors (an inductive of its own since v4.37) with
// their computed field `hashCode`: `literal` and `not` hold their argument then the word, `const`
// and `gate` their `Bool`/`Gate` byte at offset 8 after it, `ite` its three operands.

/// The constructed object as the `BVLogicalExpr` view the exports take.
fn logical(o: Obj) -> BVLogicalExpr {
    BVLogicalExpr::from_obj(o)
}

/// `BVLogicalExpr.literal._override p`: `mixHash 5 (hash p)`, `BVPred`'s derived hash.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.literal._override")]
pub fn logical_literal_override(p: BVPred) -> BVLogicalExpr {
    let h = mix(5, lean_types::derive_hand::bv_pred_hash(&p));
    logical(Obj::new_ctor(0, [p.into_obj()], 8).u64(0, h).finish())
}

/// `BVLogicalExpr.const._override b`: `mixHash 7 (hash b)` (`hash true = 11`, `hash false = 13`).
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.const._override", boxed)]
pub fn logical_const_override(b: bool) -> BVLogicalExpr {
    let h = mix(7, if b { 11 } else { 13 });
    logical(Obj::new_ctor(1, [], 9).u64(0, h).u8(8, b as u8).finish())
}

/// `BVLogicalExpr.not._override x`: `mixHash 11 x.hashCode`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.not._override")]
pub fn logical_not_override(x: BVLogicalExpr) -> BVLogicalExpr {
    let h = mix(11, x.hash_code());
    logical(Obj::new_ctor(2, [x.into_obj()], 8).u64(0, h).finish())
}

/// `BVLogicalExpr.gate._override g x y`:
/// `mixHash 13 (mixHash (hash g) (mixHash x.hashCode y.hashCode))`, the gate's hash its index.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.gate._override", boxed, repr(x0 = u8))]
pub fn logical_gate_override(g: Gate, x: BVLogicalExpr, y: BVLogicalExpr) -> BVLogicalExpr {
    let g = g as u8;
    let h = mix(13, mix(u64::from(g), mix(x.hash_code(), y.hash_code())));
    logical(
        Obj::new_ctor(3, [x.into_obj(), y.into_obj()], 9)
            .u64(0, h)
            .u8(8, g)
            .finish(),
    )
}

/// `BVLogicalExpr.ite._override d l r`:
/// `mixHash 17 (mixHash d.hashCode (mixHash l.hashCode r.hashCode))`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.BVLogicalExpr.ite._override")]
pub fn logical_ite_override(d: BVLogicalExpr, l: BVLogicalExpr, r: BVLogicalExpr) -> BVLogicalExpr {
    let h = mix(17, mix(d.hash_code(), mix(l.hash_code(), r.hash_code())));
    logical(
        Obj::new_ctor(4, [d.into_obj(), l.into_obj(), r.into_obj()], 8)
            .u64(0, h)
            .finish(),
    )
}

#[cfg(test)]
mod derived_tests {
    use lean_obj::{Nat, Obj, Value as _};
    use lean_types::init::prelude::Fin;
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
        BVBit, BVBitApi as _, BVPred,
    };

    fn hc(e: &Obj) -> u64 {
        e.ctor().expect("a BVExpr").u64(0)
    }

    /// spec 002 FR17: `BVPred`'s derived `Hashable` mixes, from its constructor's index, the width,
    /// the operands' computed `hashCode`, `BVBinPred`'s index and `getLsbD`'s `idx`, in field order.
    #[test]
    fn bv_preds_hash_their_fields_in_order() {
        let mix = lean_types::hash_eq::mix_hash;
        let e1 = super::var_override(Nat::small(8), Nat::small(0)).into_obj();
        let e2 = super::var_override(Nat::small(8), Nat::small(1)).into_obj();
        let w = Nat::small(8).into_obj();
        // `bin {w := 8} e1 .ult e2`: `ult` is BVBinPred's constructor 1, the one scalar byte.
        let bin = Obj::new_ctor(0, [w.clone(), e1.clone(), e2.clone()], 1)
            .u8(0, 1)
            .finish();
        let bin = BVPred::from_obj(bin);
        assert_eq!(
            lean_types::derive_hand::bv_pred_hash(&bin),
            mix(mix(mix(mix(0, 8), hc(&e1)), 1), hc(&e2))
        );
        let get = Obj::new_ctor(1, [w, e1.clone(), Nat::small(3).into_obj()], 0).finish();
        let get = BVPred::from_obj(get);
        assert_eq!(
            lean_types::derive_hand::bv_pred_hash(&get),
            mix(mix(mix(1, 8), hc(&e1)), 3)
        );
    }

    /// spec 002 FR17: `BVBit`'s derived `Repr` is `{ var := …, w := …, idx := … }`, as `#eval`
    /// shows a structure.
    #[test]
    fn bv_bits_repr_as_lean_s_derived_instance() {
        let b = BVBit::mk(
            Nat::small(0),
            Nat::small(8),
            Fin::from_obj(Nat::small(3).into_obj()),
        );
        let f = lean_types::derive_hand::bv_bit_repr(&b, &Nat::small(0));
        let s = crate::core_data::init::data::format::basic::pretty(
            f,
            &Nat::small(120),
            Nat::small(0),
            Nat::small(0),
        );
        assert_eq!(s.as_str(), "{ var := 0, w := 8, idx := 3 }");
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj};
    lean_obj::import! {
        pap fn p_l_std_tactic_bvdecide_bvbinop_tostring_boxed_0() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_BVBinOp_toString___boxed" / 1;
        pap fn p_l_std_tactic_bvdecide_bvbinpred_tostring_boxed_0() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_BVBinPred_toString___boxed" / 1;
        pap fn p_l_std_tactic_bvdecide_bvpred_tostring_0() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_BVPred_toString" / 1;
        pap fn p_l_std_tactic_bvdecide_bvunop_tostring_0() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_BVUnOp_toString___boxed" / 1;
        pap fn p_l_std_tactic_bvdecide_insttostringbvbit_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.BVBinOp.instToString", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_bvbinop_insttostring "Std.Tactic.BVDecide.BVBinOp.instToString" = { obj(p_l_std_tactic_bvdecide_bvbinop_tostring_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.BVBinPred.instToString", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_bvbinpred_insttostring "Std.Tactic.BVDecide.BVBinPred.instToString" = { obj(p_l_std_tactic_bvdecide_bvbinpred_tostring_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.BVPred.instToString", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_bvpred_insttostring "Std.Tactic.BVDecide.BVPred.instToString" = { obj(p_l_std_tactic_bvdecide_bvpred_tostring_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.BVUnOp.instToString", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_bvunop_insttostring "Std.Tactic.BVDecide.BVUnOp.instToString" = { obj(p_l_std_tactic_bvdecide_bvunop_tostring_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.instInhabitedBVBit", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_instinhabitedbvbit "Std.Tactic.BVDecide.instInhabitedBVBit" = {
        let v6962_x_1 = nat(1);
        let v6962_x_2 = nat(0);
        ctor(0, [v6962_x_2.clone(), v6962_x_1.clone(), v6962_x_2.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.instToStringBVBit", module = "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic")] pub c_l_std_tactic_bvdecide_insttostringbvbit "Std.Tactic.BVDecide.instToStringBVBit" = { obj(p_l_std_tactic_bvdecide_insttostringbvbit_lam_0_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "computed/derived.rs"]
pub mod derived;
