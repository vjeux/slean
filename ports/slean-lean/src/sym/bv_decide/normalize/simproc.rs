//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean` (Copyright (c)
//! 2025 Lean FRO, LLC, Apache 2.0): bv_decide's rewriting simprocs on `Sym.Simp` (the
//! bitvector and Boolean rules, their proofs, the shared-operator cache and the rule counts).
//!
//! `SimprocM := StateRefT OpCache Sym.Simp.SimpM`; the cache's maps are Lean's own (they are
//! read back by Lean code), updated in Lean's layout. The closure-taking helpers (`tryRule`,
//! `withCachedOp` and its kin, `mkLit`) are plain Rust here and stay Lean's in compiled code;
//! `rewriteSimproc` (a `Simproc` closing over the cache's `ST.Ref`) stays Lean's and runs the
//! Rust `rewriteSimproc.go`. Safe code over lean-types handles;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::lit_values::{get_bitvec_value, get_nat_value, is_nat_value};
use lean_obj::{HashEq, LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{DSimpM, SimprocM, SymM};
use lean_types::prelude::*;
use slean_base::names::NameLit;
use slean_rt::containers::HashMapExt;
use slean_rt::containers::hash_map::raw as hraw;
use slean_rt::containers::key::KeyOps;

type Res<T> = Result<T, Exception>;
type SM<'a> = SimprocM<'a>;
type Opt = Option<R>;

names! {
    BEQ_BEQ = "BEq.beq";
    BITVEC = "BitVec";
    BITVEC_ADD_NEG = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg";
    BITVEC_ADD_NEG_MUL = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg_mul";
    BITVEC_ADD_NEG_MUL_Q = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg_mul'";
    BITVEC_ADD_NEG_MUL_Q_Q = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg_mul''";
    BITVEC_ADD_NEG_MUL_Q_Q_Q = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg_mul'''";
    BITVEC_ADD_NOT = "Std.Tactic.BVDecide.Normalize.BitVec.add_not";
    BITVEC_ADD_SAME = "Std.Tactic.BVDecide.Normalize.BitVec.add_same";
    BITVEC_ADD_SHIFTLEFT_EQ_OR_SHIFTLEFT = "BitVec.add_shiftLeft_eq_or_shiftLeft";
    BITVEC_AND_CONTRA = "Std.Tactic.BVDecide.Normalize.BitVec.and_contra";
    BITVEC_AND_CONTRA_Q = "Std.Tactic.BVDecide.Normalize.BitVec.and_contra'";
    BITVEC_AND_SELF = "BitVec.and_self";
    BITVEC_APPEND_ZERO_ADD_ZERO_APPEND = "BitVec.append_zero_add_zero_append";
    BITVEC_APPEND_ZERO_WIDTH = "BitVec.append_zero_width";
    BITVEC_CAST_EQ = "BitVec.cast_eq";
    BITVEC_EXTRACTLSB_Q = "BitVec.extractLsb'";
    BITVEC_EXTRACTLSB_Q_ADD = "BitVec.extractLsb'_add";
    BITVEC_EXTRACTLSB_Q_AND = "BitVec.extractLsb'_and";
    BITVEC_EXTRACTLSB_Q_APPEND_EQ_OF_ADD_LE = "BitVec.extractLsb'_append_eq_of_add_le";
    BITVEC_EXTRACTLSB_Q_APPEND_EQ_OF_LE = "BitVec.extractLsb'_append_eq_of_le";
    BITVEC_EXTRACTLSB_Q_APPEND_EXTRACTLSB_Q_EQ_EXTRACTLSB_Q = "BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'";
    BITVEC_EXTRACTLSB_Q_EQ_SELF = "BitVec.extractLsb'_eq_self";
    BITVEC_EXTRACTLSB_Q_MUL = "BitVec.extractLsb'_mul";
    BITVEC_EXTRACTLSB_Q_NOT_OF_LT = "BitVec.extractLsb'_not_of_lt";
    BITVEC_EXTRACTLSB_Q_XOR = "BitVec.extractLsb'_xor";
    BITVEC_INSTADD = "BitVec.instAdd";
    BITVEC_INSTANDOP = "BitVec.instAndOp";
    BITVEC_INSTCOMPLEMENT = "BitVec.instComplement";
    BITVEC_INSTHAPPENDHADDNAT = "BitVec.instHAppendHAddNat";
    BITVEC_INSTHSHIFTLEFT = "BitVec.instHShiftLeft";
    BITVEC_INSTHSHIFTLEFTNAT = "BitVec.instHShiftLeftNat";
    BITVEC_INSTHSHIFTRIGHT = "BitVec.instHShiftRight";
    BITVEC_INSTHSHIFTRIGHTNAT = "BitVec.instHShiftRightNat";
    BITVEC_INSTLINEARORDERPACKAGE = "BitVec.instLinearOrderPackage";
    BITVEC_INSTMUL = "BitVec.instMul";
    BITVEC_INSTNEG = "BitVec.instNeg";
    BITVEC_INSTOROP = "BitVec.instOrOp";
    BITVEC_INSTSUB = "BitVec.instSub";
    BITVEC_INSTXOROP = "BitVec.instXorOp";
    BITVEC_MSB = "BitVec.msb";
    BITVEC_MUL_ONES = "Std.Tactic.BVDecide.Normalize.BitVec.mul_ones";
    BITVEC_MUL_TWOPOW_EQ_SHIFTLEFT = "BitVec.mul_twoPow_eq_shiftLeft";
    BITVEC_NEG_EQ_NOT_ADD = "BitVec.neg_eq_not_add";
    BITVEC_NOT_ADD = "Std.Tactic.BVDecide.Normalize.BitVec.not_add";
    BITVEC_NOT_EXTRACTLSB_Q_APPEND_NOT_EXTRACTLSB_Q_EQ_NOT_EXTRACTLSB_Q = "BitVec.not_extractLsb'_append_not_extractLsb'_eq_not_extractLsb'";
    BITVEC_OFNATCLAMP = "BitVec.ofNatClamp";
    BITVEC_ONES_MUL = "Std.Tactic.BVDecide.Normalize.BitVec.ones_mul";
    BITVEC_SETWIDTH = "BitVec.setWidth";
    BITVEC_SETWIDTH_EQ_APPEND = "BitVec.setWidth_eq_append";
    BITVEC_SETWIDTH_EQ_EXTRACTLSB_Q = "BitVec.setWidth_eq_extractLsb'";
    BITVEC_SHIFTLEFT_ADD_EQ_SHIFTLEFT_OR = "BitVec.shiftLeft_add_eq_shiftLeft_or";
    BITVEC_SHIFTLEFT_EQ_CONCAT_OF_LT = "BitVec.shiftLeft_eq_concat_of_lt";
    BITVEC_SHIFTLEFT_EQ_SHIFTLEFT_OFNATCLAMP = "BitVec.shiftLeft_eq_shiftLeft_ofNatClamp";
    BITVEC_SHIFTLEFT_EQ_ZERO = "BitVec.shiftLeft_eq_zero";
    BITVEC_SHIFTLEFT_OFNAT_EQ = "BitVec.shiftLeft_ofNat_eq";
    BITVEC_SSHIFTRIGHT = "BitVec.sshiftRight";
    BITVEC_SSHIFTRIGHT_Q = "BitVec.sshiftRight'";
    BITVEC_SSHIFTRIGHT_EQ_SSHIFTRIGHT_Q_OFNATCLAMP = "BitVec.sshiftRight_eq_sshiftRight'_ofNatClamp";
    BITVEC_SSHIFTRIGHT_Q_OFNAT_EQ_SSHIFTRIGHT = "BitVec.sshiftRight'_ofNat_eq_sshiftRight";
    BITVEC_SUB_EQ_ADD_NEG = "BitVec.sub_eq_add_neg";
    BITVEC_TONAT = "BitVec.toNat";
    BITVEC_TWOPOW_MUL_EQ_SHIFTLEFT = "BitVec.twoPow_mul_eq_shiftLeft";
    BITVEC_USHIFTRIGHT_EQ_EXTRACTLSB_Q_OF_LT = "BitVec.ushiftRight_eq_extractLsb'_of_lt";
    BITVEC_USHIFTRIGHT_EQ_USHIFTRIGHT_OFNATCLAMP = "BitVec.ushiftRight_eq_ushiftRight_ofNatClamp";
    BITVEC_USHIFTRIGHT_EQ_ZERO = "BitVec.ushiftRight_eq_zero";
    BITVEC_USHIFTRIGHT_OFNAT_EQ = "BitVec.ushiftRight_ofNat_eq";
    BITVEC_ZERO_APPEND_ADD_APPEND_ZERO = "BitVec.zero_append_add_append_zero";
    BITVEC_ZERO_WIDTH_APPEND = "BitVec.zero_width_append";
    BOOL = "Bool";
    BOOL_AND = "Bool.and";
    BOOL_AND_FALSE = "Bool.and_false";
    BOOL_AND_NOT_SELF = "Bool.and_not_self";
    BOOL_AND_SELF = "Bool.and_self";
    BOOL_AND_SELF_LEFT = "Bool.and_self_left";
    BOOL_AND_SELF_RIGHT = "Bool.and_self_right";
    BOOL_AND_TRUE = "Bool.and_true";
    BOOL_BEQ_NOT_SELF = "Bool.beq_not_self";
    BOOL_BEQ_SELF_LEFT = "Bool.beq_self_left";
    BOOL_BEQ_SELF_RIGHT = "Bool.beq_self_right";
    BOOL_COND_SELF = "Bool.cond_self";
    BOOL_EQ_TO_BEQ = "Std.Tactic.BVDecide.Normalize.Bool.eq_to_beq";
    BOOL_FALSE_AND = "Bool.false_and";
    BOOL_NOT = "Bool.not";
    BOOL_NOT_AND_SELF = "Bool.not_and_self";
    BOOL_NOT_BEQ_SELF = "Bool.not_beq_self";
    BOOL_TRUE = "Bool.true";
    BOOL_TRUE_AND = "Bool.true_and";
    COMPLEMENT_COMPLEMENT = "Complement.complement";
    COND = "cond";
    DECIDABLE_DECIDE = "Decidable.decide";
    EQ = "Eq";
    EQ_REFL = "Eq.refl";
    HADD_HADD = "HAdd.hAdd";
    HAND_HAND = "HAnd.hAnd";
    HAPPEND_HAPPEND = "HAppend.hAppend";
    HMUL_HMUL = "HMul.hMul";
    HOR_HOR = "HOr.hOr";
    HPOW_HPOW = "HPow.hPow";
    HSHIFTLEFT_HSHIFTLEFT = "HShiftLeft.hShiftLeft";
    HSHIFTRIGHT_HSHIFTRIGHT = "HShiftRight.hShiftRight";
    HSUB_HSUB = "HSub.hSub";
    HXOR_HXOR = "HXor.hXor";
    INSTADDNAT = "instAddNat";
    INSTDECIDABLEEQNAT = "instDecidableEqNat";
    INSTHADD = "instHAdd";
    INSTHANDOFANDOP = "instHAndOfAndOp";
    INSTHMUL = "instHMul";
    INSTHOROFOROP = "instHOrOfOrOp";
    INSTHPOW = "instHPow";
    INSTHSUB = "instHSub";
    INSTHXOROFXOROP = "instHXorOfXorOp";
    INSTLENAT = "instLENat";
    INSTLTNAT = "instLTNat";
    INSTNATPOWNAT = "instNatPowNat";
    INSTPOWNAT = "instPowNat";
    LE_LE = "LE.le";
    LT_LT = "LT.lt";
    NAT = "Nat";
    NAT_DECLE = "Nat.decLe";
    NAT_DECLT = "Nat.decLt";
    NEG_NEG = "Neg.neg";
    OF_DECIDE_EQ_TRUE = "of_decide_eq_true";
    STD_LINEARORDERPACKAGE_TOLINEARPREORDERPACKAGE = "Std.LinearOrderPackage.toLinearPreorderPackage";
    STD_LINEARPREORDERPACKAGE_TOPREORDERPACKAGE = "Std.LinearPreorderPackage.toPreorderPackage";
    STD_PREORDERPACKAGE_TOBEQ = "Std.PreorderPackage.toBEq";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_LEFT_EQ_SELF = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_left_eq_self";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_LEFT_INJ = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_left_inj";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_LEFT_INJ_Q = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_left_inj'";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_RIGHT_EQ_SELF = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_right_eq_self";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_RIGHT_INJ = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_right_inj";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_RIGHT_INJ_Q = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_right_inj'";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ALLONES_EQ_AND = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.allOnes_eq_and";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_AND_EQ_ALLONES = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.and_eq_allOnes";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_NOT_EQ_COMM = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.not_eq_comm";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_NOT_EQ_COMM_Q = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.not_eq_comm'";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_SELF_EQ_ADD_LEFT = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.self_eq_add_left";
    STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_SELF_EQ_ADD_RIGHT = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.self_eq_add_right";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_ADD_CONST_BEQ_CONST = "Std.Tactic.BVDecide.Normalize.BitVec.add_const_beq_const";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_AND_ONES = "Std.Tactic.BVDecide.Normalize.BitVec.and_ones";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_APPEND_CONST_LEFT = "Std.Tactic.BVDecide.Normalize.BitVec.append_const_left";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_APPEND_CONST_RIGHT = "Std.Tactic.BVDecide.Normalize.BitVec.append_const_right";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_BEQ_NOT_ITE = "Std.Tactic.BVDecide.Normalize.BitVec.beq_not_ite";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_BEQ_NOT_ITE_Q = "Std.Tactic.BVDecide.Normalize.BitVec.beq_not_ite'";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_BEQ_SELF_EQ_TRUE = "Std.Tactic.BVDecide.Normalize.BitVec.beq_self_eq_true";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_CONST_ADD_BEQ_CONST = "Std.Tactic.BVDecide.Normalize.BitVec.const_add_beq_const";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_CONST_BEQ_ADD_CONST_BEQ = "Std.Tactic.BVDecide.Normalize.BitVec.const_beq_add_const_beq";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_CONST_BEQ_CONST_ADD_BEQ = "Std.Tactic.BVDecide.Normalize.BitVec.const_beq_const_add_beq";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_EXTRACTLSB_Q_EQ_SETWIDTH_USHIFTRIGHT = "Std.Tactic.BVDecide.Normalize.BitVec.extractLsb'_eq_setWidth_ushiftRight";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_EXTRACTLSB_Q_ITE = "Std.Tactic.BVDecide.Normalize.BitVec.extractLsb'_ite";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_LT_IRREFL = "Std.Tactic.BVDecide.Normalize.BitVec.lt_irrefl";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_MAX_ULT_Q = "Std.Tactic.BVDecide.Normalize.BitVec.max_ult'";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_NEG_ADD = "Std.Tactic.BVDecide.Normalize.BitVec.neg_add";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_NOT_ITE_BEQ = "Std.Tactic.BVDecide.Normalize.BitVec.not_ite_beq";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_NOT_ITE_BEQ_Q = "Std.Tactic.BVDecide.Normalize.BitVec.not_ite_beq'";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_ONES_AND = "Std.Tactic.BVDecide.Normalize.BitVec.ones_and";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_OR_ELIM = "Std.Tactic.BVDecide.Normalize.BitVec.or_elim";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_SIGNEXTEND_ELIM = "Std.Tactic.BVDecide.Normalize.BitVec.signExtend_elim";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_SIGNEXTEND_ELIM_Q = "Std.Tactic.BVDecide.Normalize.BitVec.signExtend_elim'";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_UDIV_OFNAT_EQ_OF_LT = "Std.Tactic.BVDecide.Normalize.BitVec.udiv_ofNat_eq_of_lt";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_ULT_MAX_Q = "Std.Tactic.BVDecide.Normalize.BitVec.ult_max'";
    STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_USHIFTRIGHT_SELF = "Std.Tactic.BVDecide.Normalize.BitVec.ushiftRight_self";
    STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_BEQ_SELF_EQ_TRUE = "Std.Tactic.BVDecide.Normalize.Bool.beq_self_eq_true";
    STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_LEFT = "Std.Tactic.BVDecide.Normalize.Bool.ite_ite_left";
    STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_LEFT_Q = "Std.Tactic.BVDecide.Normalize.Bool.ite_ite_left'";
    STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_LEFT_Q_Q = "Std.Tactic.BVDecide.Normalize.Bool.ite_ite_left''";
    STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_RIGHT = "Std.Tactic.BVDecide.Normalize.Bool.ite_ite_right";
    STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_RIGHT_Q = "Std.Tactic.BVDecide.Normalize.Bool.ite_ite_right'";
    STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_RIGHT_Q_Q = "Std.Tactic.BVDecide.Normalize.Bool.ite_ite_right''";
    STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_OR_ELIM = "Std.Tactic.BVDecide.Normalize.Bool.or_elim";
    OF_NAT_OF_NAT = "OfNat.ofNat";
    BOOL_TRUE_C = "Bool.true";
    BOOL_FALSE_C = "Bool.false";
    BITVEC_OF_NAT_LIT = "BitVec.ofNat";
    P_BITVEC_OF_NAT = "BitVec.ofNat";
    P_BOOL_OR = "Bool.or";
    P_HDIV = "HDiv.hDiv";
    P_BITVEC_CAST = "BitVec.cast";
    P_BITVEC_ULT = "BitVec.ult";
    P_BITVEC_SIGN_EXTEND = "BitVec.signExtend";
    BOOL_OF_PROP = "Std.Tactic.BVDecide.Bool.ofProp";
    BOOL_EQ_OF_PROP_EQ_TRUE = "Std.Tactic.BVDecide.Bool.eq_ofProp_eq_true";
}

// ----- Monad plumbing

/// The `SymM` layer of a `SimprocM` handle.
fn sym<'b, 'a>(d: &'b mut SM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut().inner_mut().inner_mut()
}

/// `Sym.share e`.
fn share(d: &mut SM<'_>, e: Expr) -> Res<Expr> {
    crate::sym::sym_m::share(sym(d), e)
}

fn c(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

fn levels(ls: &[Level]) -> lean_types::List<Level> {
    ls.iter().rev().fold(lean_types::List::nil(), |l, u| {
        lean_types::List::cons(u.clone(), l)
    })
}

fn cl(n: &Name, ls: &[Level]) -> Expr {
    Expr::r#const(n.clone(), levels(ls))
}

fn l0() -> Level {
    Level::zero()
}

fn l1() -> Level {
    Level::succ(Level::zero())
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `a == b` on expressions (`Expr.eqv`).
fn eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

fn step(e: Expr, proof: Expr) -> R {
    R::step(e, proof, false, false)
}

fn step_done(e: Expr, proof: Expr) -> R {
    R::step(e, proof, true, false)
}

fn rfl() -> R {
    R::rfl(false, false)
}

/// `let_expr f args := e`: `e`'s arguments when it is `f` applied to `n` of them.
fn le(e: &Expr, f: &Name, n: usize) -> Option<Vec<Expr>> {
    let (h, args) = spine(e);
    app_of(&h, &args, f, n).map(|a| a.to_vec())
}

/// `e.isAppOf n`.
fn is_app_of(e: &Expr, n: &Name) -> bool {
    crate::data::vocab::expr::is_app_of(e, n)
}

fn nat_lit(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

fn pow2(w: &Nat) -> Nat {
    slean_rt::nat::pow(&Nat::small(2), w)
}

/// `n#w`'s value: `n % 2^w`.
fn bv_val(w: &Nat, n: &Nat) -> Nat {
    n.modulo(&pow2(w))
}

/// `-1#w`'s value: `2^w - 1`.
fn bv_ones(w: &Nat) -> Nat {
    pow2(w).sub(&Nat::small(1))
}

/// `getWidth? wExpr`: the width `w` when `wExpr` is a literal and bit-vectors of width `w` are
/// safe to evaluate (`isSafeBitVecWidth`).
fn get_width_q(w_expr: &Expr) -> Option<Nat> {
    let w = get_nat_value(w_expr)?;
    crate::env::safe_exponentiation::is_safe_bit_vec_width(&w).then_some(w)
}

/// The bitvector literal of a `getBitVecValue?` result.
fn bvv(e: &Expr) -> Option<(Nat, Nat)> {
    get_bitvec_value(e).map(|v| (v.n().clone(), v.val().to_fin().val().clone()))
}

/// `mkLit (n#w)`: `toExpr` of the bitvector (`BitVec.ofNat w n`), shared.
fn lit_bv(d: &mut SM<'_>, w: &Nat, n: &Nat) -> Res<Expr> {
    let e = app(
        c(BITVEC_OF_NAT_LIT.get()),
        &[&nat_lit(w), &nat_lit(&bv_val(w, n))],
    );
    share(d, e)
}

/// `mkLit n` for a `Nat`, shared.
fn lit_nat(d: &mut SM<'_>, n: &Nat) -> Res<Expr> {
    share(d, nat_lit(n))
}

/// `mkLit b` for a `Bool`, shared.
fn lit_bool(d: &mut SM<'_>, b: bool) -> Res<Expr> {
    share(
        d,
        c(if b {
            BOOL_TRUE_C.get()
        } else {
            BOOL_FALSE_C.get()
        }),
    )
}

// ----- The cache

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash;

/// `Hashable`/`BEq` of `Sym.ExprPtr × Name` (`hashPtrExpr`, pointer equality, `Name.hash`).
struct PtrNameOps;

impl KeyOps for PtrNameOps {
    fn hash(&self, k: &Obj) -> u64 {
        let p = lean_types::Prod::<ExprPtr, Name>::cast_ref(k);
        mix_hash(
            crate::sym::expr_ptr::hash_ptr_expr(p.fst().expr()),
            <lean_types::init::prelude::kinds::Name as HashEq>::lean_hash(p.snd().obj()),
        )
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let (a, b) = (
            lean_types::Prod::<ExprPtr, Name>::cast_ref(a),
            lean_types::Prod::<ExprPtr, Name>::cast_ref(b),
        );
        crate::sym::expr_ptr::is_same_expr(a.fst().expr(), b.fst().expr())
            && <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(
                a.snd().obj(),
                b.snd().obj(),
            )
    }
}

type Ptr3 = lean_types::Prod<ExprPtr, lean_types::Prod<ExprPtr, ExprPtr>>;

/// `Hashable`/`BEq` of `Sym.ExprPtr × Sym.ExprPtr × Sym.ExprPtr`.
struct Ptr3Ops;

impl KeyOps for Ptr3Ops {
    fn hash(&self, k: &Obj) -> u64 {
        let p = Ptr3::cast_ref(k);
        mix_hash(
            crate::sym::expr_ptr::hash_ptr_expr(p.fst().expr()),
            mix_hash(
                crate::sym::expr_ptr::hash_ptr_expr(p.snd().fst().expr()),
                crate::sym::expr_ptr::hash_ptr_expr(p.snd().snd().expr()),
            ),
        )
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let (a, b) = (Ptr3::cast_ref(a), Ptr3::cast_ref(b));
        crate::sym::expr_ptr::is_same_expr(a.fst().expr(), b.fst().expr())
            && crate::sym::expr_ptr::is_same_expr(a.snd().fst().expr(), b.snd().fst().expr())
            && crate::sym::expr_ptr::is_same_expr(a.snd().snd().expr(), b.snd().snd().expr())
    }
}

/// `countRule rule`: one more firing of `rule`.
pub fn count_rule(d: &mut SM<'_>, rule: NameLit) {
    count_rule_name(d, crate::data::names::of(rule));
}

/// `countRule rule` for a rule name.
pub fn count_rule_name(d: &mut SM<'_>, rule: Name) {
    d.state().update(|s| {
        let stats: HashMap<Name, Nat> = s.statistics().clone();
        let n = stats
            .get(&rule)
            .cloned()
            .unwrap_or_else(|| Nat::small(0))
            .add(&Nat::small(1));
        s.with_statistics(stats.insert(rule, n))
    });
}

/// `tryRule rule x`: `x`'s step, counted.
fn try_rule(d: &mut SM<'_>, rule: NameLit, x: impl FnOnce(&mut SM<'_>) -> Res<Opt>) -> Res<Opt> {
    let Some(r) = x(d)? else {
        return Ok(None);
    };
    count_rule(d, rule);
    Ok(Some(r))
}

/// `mkBitVecTy wExpr`.
pub fn mk_bit_vec_ty(w: &Expr) -> Expr {
    Expr::app(c(BITVEC.get()), w.clone())
}

/// `withCachedOp wExpr id fill x`: the operator for the width, filled once.
fn with_cached_op<T>(
    d: &mut SM<'_>,
    w: &Expr,
    id: &Name,
    fill: impl FnOnce(&mut SM<'_>, &Expr) -> Res<Expr>,
    x: impl FnOnce(&mut SM<'_>, Expr) -> Res<T>,
) -> Res<T> {
    let key = lean_types::Prod::new(ExprPtr::mk(w.clone()), id.clone());
    let hit = d.with_state(|s| {
        hraw::find_entry(&PtrNameOps, s.one_width_cache().obj(), key.obj())
            .map(|(_, v)| Expr::cast_ref(v).clone())
    });
    if let Some(op) = hit {
        return x(d, op);
    }
    let value = fill(d, w)?;
    let v2 = value.clone();
    d.state().update(|s| {
        let m = hraw::insert(
            &PtrNameOps,
            s.one_width_cache().clone().into_obj(),
            key.into_obj(),
            v2.into_obj(),
            true,
        );
        s.with_one_width_cache(Value::from_obj(m))
    });
    x(d, value)
}

/// `withExtractOp wExpr startExpr lenExpr x`.
fn with_extract_op<T>(
    d: &mut SM<'_>,
    w: &Expr,
    start: &Expr,
    len: &Expr,
    x: impl FnOnce(&mut SM<'_>, Expr) -> Res<T>,
) -> Res<T> {
    let key: Ptr3 = lean_types::Prod::new(
        ExprPtr::mk(w.clone()),
        lean_types::Prod::new(ExprPtr::mk(start.clone()), ExprPtr::mk(len.clone())),
    );
    let hit = d.with_state(|s| {
        hraw::find_entry(&Ptr3Ops, s.extract_cache().obj(), key.obj())
            .map(|(_, v)| Expr::cast_ref(v).clone())
    });
    if let Some(op) = hit {
        return x(d, op);
    }
    let value = share(d, app(c(BITVEC_EXTRACTLSB_Q.get()), &[w, start, len]))?;
    let v2 = value.clone();
    d.state().update(|s| {
        let m = hraw::insert(
            &Ptr3Ops,
            s.extract_cache().clone().into_obj(),
            key.into_obj(),
            v2.into_obj(),
            true,
        );
        s.with_extract_cache(Value::from_obj(m))
    });
    x(d, value)
}

/// `withAppendOp wlExpr wrExpr wResExpr x`.
fn with_append_op<T>(
    d: &mut SM<'_>,
    wl: &Expr,
    wr: &Expr,
    wres: &Expr,
    x: impl FnOnce(&mut SM<'_>, Expr) -> Res<T>,
) -> Res<T> {
    let key: Ptr3 = lean_types::Prod::new(
        ExprPtr::mk(wl.clone()),
        lean_types::Prod::new(ExprPtr::mk(wr.clone()), ExprPtr::mk(wres.clone())),
    );
    let hit = d.with_state(|s| {
        hraw::find_entry(&Ptr3Ops, s.append_cache().obj(), key.obj())
            .map(|(_, v)| Expr::cast_ref(v).clone())
    });
    if let Some(op) = hit {
        return x(d, op);
    }
    let (lty, rty, resty) = (mk_bit_vec_ty(wl), mk_bit_vec_ty(wr), mk_bit_vec_ty(wres));
    let inst = app(c(BITVEC_INSTHAPPENDHADDNAT.get()), &[wl, wr]);
    let value = share(
        d,
        app(
            cl(HAPPEND_HAPPEND.get(), &[l0(), l0(), l0()]),
            &[&lty, &rty, &resty, &inst],
        ),
    )?;
    let v2 = value.clone();
    d.state().update(|s| {
        let m = hraw::insert(
            &Ptr3Ops,
            s.append_cache().clone().into_obj(),
            key.into_obj(),
            v2.into_obj(),
            true,
        );
        s.with_append_cache(Value::from_obj(m))
    });
    x(d, value)
}

/// `withCachedUnOp wExpr id operand fill`.
fn with_cached_un_op(
    d: &mut SM<'_>,
    w: &Expr,
    id: &Name,
    operand: &Expr,
    fill: impl FnOnce(&mut SM<'_>, &Expr) -> Res<Expr>,
) -> Res<Expr> {
    with_cached_op(d, w, id, fill, |d, op| {
        share(d, Expr::app(op, operand.clone()))
    })
}

/// `withCachedBinOp wExpr id lhs rhs fill`.
fn with_cached_bin_op(
    d: &mut SM<'_>,
    w: &Expr,
    id: &Name,
    lhs: &Expr,
    rhs: &Expr,
    fill: impl FnOnce(&mut SM<'_>, &Expr) -> Res<Expr>,
) -> Res<Expr> {
    with_cached_op(d, w, id, fill, |d, op| share(d, app(op, &[lhs, rhs])))
}

/// `mkDecideProofWith p inst`: `of_decide_eq_true p inst (rfl : decide p = true)`.
pub fn mk_decide_proof_with(p: &Expr, inst: &Expr) -> Expr {
    let dec_p = app(c(DECIDABLE_DECIDE.get()), &[p, inst]);
    let bool_ty = c(BOOL.get());
    let t = c(BOOL_TRUE.get());
    let dec_eq_true = app(cl(EQ.get(), &[l1()]), &[&bool_ty, &dec_p, &t]);
    let h = app(cl(EQ_REFL.get(), &[l1()]), &[&bool_ty, &t]);
    let h = crate::meta::app_builder::exports::mk_expected_prop_hint_e(h, dec_eq_true);
    app(c(OF_DECIDE_EQ_TRUE.get()), &[p, inst, &h])
}

// ----- Builders (`Normalize.BitVec.*`, `Normalize.Bool.*`, `Normalize.Nat.*`)

/// A cached unary `BitVec w` operator `op ty inst` (`Complement.complement`, `Neg.neg`).
fn bv_un(d: &mut SM<'_>, e: &Expr, w: &Expr, id: &Name, inst_n: &Name, op: &Name) -> Res<Expr> {
    with_cached_un_op(d, w, id, e, |d, w| {
        let ty = mk_bit_vec_ty(w);
        let inst = Expr::app(c(inst_n), w.clone());
        share(d, app(cl(op, &[l0()]), &[&ty, &inst]))
    })
}

/// A cached binary `BitVec w` operator `op ty ty ty (hinst ty (inst w))`.
fn bv_bin(
    d: &mut SM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    w: &Expr,
    id: &Name,
    hinst: &Name,
    op: &Name,
) -> Res<Expr> {
    with_cached_bin_op(d, w, id, lhs, rhs, |d, w| {
        let ty = mk_bit_vec_ty(w);
        let inst = app(cl(hinst, &[l0()]), &[&ty, &Expr::app(c(id), w.clone())]);
        share(d, app(cl(op, &[l0(), l0(), l0()]), &[&ty, &ty, &ty, &inst]))
    })
}

/// `BitVec.mkComplement e wExpr`.
pub fn bv_mk_complement(d: &mut SM<'_>, e: &Expr, w: &Expr) -> Res<Expr> {
    bv_un(
        d,
        e,
        w,
        BITVEC_INSTCOMPLEMENT.get(),
        BITVEC_INSTCOMPLEMENT.get(),
        COMPLEMENT_COMPLEMENT.get(),
    )
}

/// `BitVec.mkNeg e wExpr`.
pub fn bv_mk_neg(d: &mut SM<'_>, e: &Expr, w: &Expr) -> Res<Expr> {
    bv_un(
        d,
        e,
        w,
        BITVEC_INSTNEG.get(),
        BITVEC_INSTNEG.get(),
        NEG_NEG.get(),
    )
}

/// `BitVec.mkOr lhs rhs wExpr`.
pub fn bv_mk_or(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    bv_bin(
        d,
        lhs,
        rhs,
        w,
        BITVEC_INSTOROP.get(),
        INSTHOROFOROP.get(),
        HOR_HOR.get(),
    )
}

/// `BitVec.mkAnd lhs rhs wExpr`.
pub fn bv_mk_and(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    bv_bin(
        d,
        lhs,
        rhs,
        w,
        BITVEC_INSTANDOP.get(),
        INSTHANDOFANDOP.get(),
        HAND_HAND.get(),
    )
}

/// `BitVec.mkXor lhs rhs wExpr`.
pub fn bv_mk_xor(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    bv_bin(
        d,
        lhs,
        rhs,
        w,
        BITVEC_INSTXOROP.get(),
        INSTHXOROFXOROP.get(),
        HXOR_HXOR.get(),
    )
}

/// `BitVec.mkAdd lhs rhs wExpr`.
pub fn bv_mk_add(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    bv_bin(
        d,
        lhs,
        rhs,
        w,
        BITVEC_INSTADD.get(),
        INSTHADD.get(),
        HADD_HADD.get(),
    )
}

/// `BitVec.mkSub lhs rhs wExpr`.
pub fn bv_mk_sub(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    bv_bin(
        d,
        lhs,
        rhs,
        w,
        BITVEC_INSTSUB.get(),
        INSTHSUB.get(),
        HSUB_HSUB.get(),
    )
}

/// `BitVec.mkMul lhs rhs wExpr`.
pub fn bv_mk_mul(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    bv_bin(
        d,
        lhs,
        rhs,
        w,
        BITVEC_INSTMUL.get(),
        INSTHMUL.get(),
        HMUL_HMUL.get(),
    )
}

/// `BitVec.mkAppend lhs rhs wlExpr wrExpr wResExpr`.
pub fn bv_mk_append(
    d: &mut SM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    wl: &Expr,
    wr: &Expr,
    wres: &Expr,
) -> Res<Expr> {
    with_append_op(d, wl, wr, wres, |d, op| share(d, app(op, &[lhs, rhs])))
}

/// A cached `BitVec w` shift by a `Nat`: `op ty Nat ty (inst w)`.
fn bv_nat_shift(
    d: &mut SM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    w: &Expr,
    inst_n: &Name,
    op: &Name,
) -> Res<Expr> {
    with_cached_bin_op(d, w, inst_n, lhs, rhs, |d, w| {
        let ty = mk_bit_vec_ty(w);
        let inst = Expr::app(c(inst_n), w.clone());
        share(
            d,
            app(
                cl(op, &[l0(), l0(), l0()]),
                &[&ty, &c(NAT.get()), &ty, &inst],
            ),
        )
    })
}

/// `BitVec.mkNatShiftRight lhs rhs wExpr`.
pub fn bv_mk_nat_shift_right(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    bv_nat_shift(
        d,
        lhs,
        rhs,
        w,
        BITVEC_INSTHSHIFTRIGHTNAT.get(),
        HSHIFTRIGHT_HSHIFTRIGHT.get(),
    )
}

/// `BitVec.mkNatShiftLeft lhs rhs wExpr`.
pub fn bv_mk_nat_shift_left(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    bv_nat_shift(
        d,
        lhs,
        rhs,
        w,
        BITVEC_INSTHSHIFTLEFTNAT.get(),
        HSHIFTLEFT_HSHIFTLEFT.get(),
    )
}

/// A `BitVec w` shift by a `BitVec v`, shared.
fn bv_bv_shift(
    s: &mut SymM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    w: &Expr,
    v: &Expr,
    inst_n: &Name,
    op: &Name,
) -> Res<Expr> {
    let (lty, rty) = (mk_bit_vec_ty(w), mk_bit_vec_ty(v));
    let inst = app(c(inst_n), &[w, v]);
    crate::sym::sym_m::share(
        s,
        app(
            cl(op, &[l0(), l0(), l0()]),
            &[&lty, &rty, &lty, &inst, lhs, rhs],
        ),
    )
}

/// `BitVec.mkBvShiftRight lhs rhs wExpr vExpr`.
pub fn bv_mk_bv_shift_right(
    s: &mut SymM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    w: &Expr,
    v: &Expr,
) -> Res<Expr> {
    bv_bv_shift(
        s,
        lhs,
        rhs,
        w,
        v,
        BITVEC_INSTHSHIFTRIGHT.get(),
        HSHIFTRIGHT_HSHIFTRIGHT.get(),
    )
}

/// `BitVec.mkBvShiftLeft lhs rhs wExpr vExpr`.
pub fn bv_mk_bv_shift_left(
    s: &mut SymM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    w: &Expr,
    v: &Expr,
) -> Res<Expr> {
    bv_bv_shift(
        s,
        lhs,
        rhs,
        w,
        v,
        BITVEC_INSTHSHIFTLEFT.get(),
        HSHIFTLEFT_HSHIFTLEFT.get(),
    )
}

/// `BitVec.mkSshiftRight' lhs rhs wExpr vExpr`.
pub fn bv_mk_sshift_right_q(
    s: &mut SymM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    w: &Expr,
    v: &Expr,
) -> Res<Expr> {
    crate::sym::sym_m::share(s, app(c(BITVEC_SSHIFTRIGHT_Q.get()), &[w, v, lhs, rhs]))
}

/// `BitVec.mkOfNatClamp vExpr nExpr`.
pub fn bv_mk_of_nat_clamp(s: &mut SymM<'_>, v: &Expr, n: &Expr) -> Res<Expr> {
    crate::sym::sym_m::share(s, app(c(BITVEC_OFNATCLAMP.get()), &[v, n]))
}

/// `BitVec.mkSetWidth oldWidthExpr newWidthExpr target`.
pub fn bv_mk_set_width(s: &mut SymM<'_>, old: &Expr, new: &Expr, target: &Expr) -> Res<Expr> {
    crate::sym::sym_m::share(s, app(c(BITVEC_SETWIDTH.get()), &[old, new, target]))
}

/// `BitVec.mkBEq lhs rhs wExpr`: `BEq.beq` through the linear-order package's instance (>= v4.36)
/// or `instBEqOfDecidableEq (instDecidableEqBitVec w)` (<= v4.35).
pub fn bv_mk_beq(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr, w: &Expr) -> Res<Expr> {
    with_cached_bin_op(
        d,
        w,
        BITVEC_INSTLINEARORDERPACKAGE.get(),
        lhs,
        rhs,
        |d, w| {
            let ty = mk_bit_vec_ty(w);
            let inst = Expr::app(c(BITVEC_INSTLINEARORDERPACKAGE.get()), w.clone());
            let inst = app(
                cl(
                    STD_LINEARORDERPACKAGE_TOLINEARPREORDERPACKAGE.get(),
                    &[l0()],
                ),
                &[&ty, &inst],
            );
            let inst = app(
                cl(STD_LINEARPREORDERPACKAGE_TOPREORDERPACKAGE.get(), &[l0()]),
                &[&ty, &inst],
            );
            let inst = app(cl(STD_PREORDERPACKAGE_TOBEQ.get(), &[l0()]), &[&ty, &inst]);
            share(d, app(cl(BEQ_BEQ.get(), &[l0()]), &[&ty, &inst]))
        },
    )
}

/// `BitVec.mkExtractLsb' wExpr startExpr lenExpr target`.
pub fn bv_mk_extract_lsb_q(
    d: &mut SM<'_>,
    w: &Expr,
    start: &Expr,
    len: &Expr,
    target: &Expr,
) -> Res<Expr> {
    with_extract_op(d, w, start, len, |d, e| {
        share(d, Expr::app(e, target.clone()))
    })
}

/// `BitVec.mkSshiftRight e sExpr wExpr`.
pub fn bv_mk_sshift_right(d: &mut SM<'_>, e: &Expr, s_expr: &Expr, w: &Expr) -> Res<Expr> {
    with_cached_bin_op(d, w, BITVEC_SSHIFTRIGHT.get(), e, s_expr, |d, w| {
        share(d, Expr::app(c(BITVEC_SSHIFTRIGHT.get()), w.clone()))
    })
}

/// `BitVec.mkMsb e wExpr`.
pub fn bv_mk_msb(d: &mut SM<'_>, e: &Expr, w: &Expr) -> Res<Expr> {
    with_cached_un_op(d, w, BITVEC_MSB.get(), e, |d, w| {
        share(d, Expr::app(c(BITVEC_MSB.get()), w.clone()))
    })
}

/// `BitVec.mkCast wExpr target`: `BitVec.cast (Eq.refl wExpr) target`, shared.
pub fn bv_mk_cast(s: &mut SymM<'_>, w_expr: &Expr, target: &Expr) -> Res<Expr> {
    let h = app(cl(EQ_REFL.get(), &[l1()]), &[&c(NAT.get()), w_expr]);
    crate::sym::sym_m::share(
        s,
        app(c(P_BITVEC_CAST.get()), &[w_expr, w_expr, &h, target]),
    )
}

/// `Bool.mkNot e`.
pub fn bool_mk_not(s: &mut SymM<'_>, e: &Expr) -> Res<Expr> {
    crate::sym::sym_m::share(s, Expr::app(c(BOOL_NOT.get()), e.clone()))
}

/// `Bool.mkAnd lhs rhs`.
pub fn bool_mk_and(s: &mut SymM<'_>, lhs: &Expr, rhs: &Expr) -> Res<Expr> {
    crate::sym::sym_m::share(s, app(c(BOOL_AND.get()), &[lhs, rhs]))
}

/// `Nat.mkDecideProofEq lhs rhs`.
pub fn nat_mk_decide_proof_eq(lhs: &Expr, rhs: &Expr) -> Expr {
    let p = app(cl(EQ.get(), &[l1()]), &[&c(NAT.get()), lhs, rhs]);
    let inst = app(c(INSTDECIDABLEEQNAT.get()), &[lhs, rhs]);
    mk_decide_proof_with(&p, &inst)
}

/// `Nat.mkDecideProofLt lhs rhs`.
pub fn nat_mk_decide_proof_lt(lhs: &Expr, rhs: &Expr) -> Expr {
    let p = app(
        cl(LT_LT.get(), &[l0()]),
        &[&c(NAT.get()), &c(INSTLTNAT.get()), lhs, rhs],
    );
    let inst = app(c(NAT_DECLT.get()), &[lhs, rhs]);
    mk_decide_proof_with(&p, &inst)
}

/// `Nat.mkDecideProofLe lhs rhs`.
pub fn nat_mk_decide_proof_le(lhs: &Expr, rhs: &Expr) -> Expr {
    let p = app(
        cl(LE_LE.get(), &[l0()]),
        &[&c(NAT.get()), &c(INSTLENAT.get()), lhs, rhs],
    );
    let inst = app(c(NAT_DECLE.get()), &[lhs, rhs]);
    mk_decide_proof_with(&p, &inst)
}

/// `Nat.mkPow lhs rhs`.
pub fn nat_mk_pow(s: &mut SymM<'_>, lhs: &Expr, rhs: &Expr) -> Res<Expr> {
    let ty = c(NAT.get());
    let inst_pow = app(
        cl(INSTPOWNAT.get(), &[l0()]),
        &[&ty, &c(INSTNATPOWNAT.get())],
    );
    let inst = app(cl(INSTHPOW.get(), &[l0(), l0()]), &[&ty, &ty, &inst_pow]);
    crate::sym::sym_m::share(
        s,
        app(
            cl(HPOW_HPOW.get(), &[l0(), l0(), l0()]),
            &[&ty, &ty, &ty, &inst, lhs, rhs],
        ),
    )
}

/// `Nat.mkAdd lhs rhs`.
pub fn nat_mk_add(s: &mut SymM<'_>, lhs: &Expr, rhs: &Expr) -> Res<Expr> {
    let ty = c(NAT.get());
    let inst = app(cl(INSTHADD.get(), &[l0()]), &[&ty, &c(INSTADDNAT.get())]);
    crate::sym::sym_m::share(
        s,
        app(
            cl(HADD_HADD.get(), &[l0(), l0(), l0()]),
            &[&ty, &ty, &ty, &inst, lhs, rhs],
        ),
    )
}

// ----- Rules

/// `bvAnd ty lhs rhs`.
pub fn bv_and(d: &mut SM<'_>, ty: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(ty, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = a[0].clone();
    if eqv(lhs, rhs) {
        count_rule(d, name!("bvAnd.andSelf"));
        return Ok(step(
            lhs.clone(),
            app(c(BITVEC_AND_SELF.get()), &[&w_expr, lhs]),
        ));
    }
    let Some(w) = get_width_q(&w_expr) else {
        return Ok(rfl());
    };
    // notAnd
    if let Some(s) = try_rule(d, name!("bvAnd.notAnd"), |d| {
        let Some(a) = le(lhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        if !eqv(&a[2], rhs) {
            return Ok(None);
        }
        let proof = app(c(BITVEC_AND_CONTRA_Q.get()), &[&w_expr, rhs]);
        Ok(Some(step(lit_bv(d, &w, &Nat::small(0))?, proof)))
    })? {
        return Ok(s);
    }
    // andNot
    if let Some(s) = try_rule(d, name!("bvAnd.andNot"), |d| {
        let Some(a) = le(rhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        if !eqv(lhs, &a[2]) {
            return Ok(None);
        }
        let proof = app(c(BITVEC_AND_CONTRA.get()), &[&w_expr, lhs]);
        Ok(Some(step(lit_bv(d, &w, &Nat::small(0))?, proof)))
    })? {
        return Ok(s);
    }
    // onesAnd
    if let Some(s) = try_rule(d, name!("bvAnd.onesAnd"), |_| {
        let Some((w2, v)) = bvv(lhs) else {
            return Ok(None);
        };
        if v != bv_ones(&w2) {
            return Ok(None);
        }
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_ONES_AND.get()),
            &[&w_expr, rhs],
        );
        Ok(Some(step(rhs.clone(), proof)))
    })? {
        return Ok(s);
    }
    // andOnes
    if let Some(s) = try_rule(d, name!("bvAnd.andOnes"), |_| {
        let Some((w2, v)) = bvv(rhs) else {
            return Ok(None);
        };
        if v != bv_ones(&w2) {
            return Ok(None);
        }
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_AND_ONES.get()),
            &[&w_expr, lhs],
        );
        Ok(Some(step(lhs.clone(), proof)))
    })? {
        return Ok(s);
    }
    Ok(rfl())
}

/// `bvAdd ty lhs rhs`.
pub fn bv_add(d: &mut SM<'_>, ty: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(ty, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = a[0].clone();
    let Some(w) = get_width_q(&w_expr) else {
        return Ok(rfl());
    };
    if eqv(lhs, rhs) {
        let two = lit_bv(d, &w, &Nat::small(2))?;
        let expr = bv_mk_mul(d, lhs, &two, &w_expr)?;
        count_rule(d, name!("bvAdd.addSame"));
        return Ok(step(expr, app(c(BITVEC_ADD_SAME.get()), &[&w_expr, lhs])));
    }
    let ones = bv_ones(&w);
    // notAdd
    if let Some(s) = try_rule(d, name!("bvAdd.notAdd"), |d| {
        let Some(a) = le(lhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        if !eqv(&a[2], rhs) {
            return Ok(None);
        }
        let proof = app(c(BITVEC_NOT_ADD.get()), &[&w_expr, rhs]);
        Ok(Some(step(lit_bv(d, &w, &ones)?, proof)))
    })? {
        return Ok(s);
    }
    // addNot
    if let Some(s) = try_rule(d, name!("bvAdd.addNot"), |d| {
        let Some(a) = le(rhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        if !eqv(lhs, &a[2]) {
            return Ok(None);
        }
        let proof = app(c(BITVEC_ADD_NOT.get()), &[&w_expr, lhs]);
        Ok(Some(step(lit_bv(d, &w, &ones)?, proof)))
    })? {
        return Ok(s);
    }
    // addNeg
    if let Some(s) = try_rule(d, name!("bvAdd.addNeg"), |d| {
        let Some(a) = le(rhs, HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let (rlhs, rrhs) = (&a[4], &a[5]);
        let Some((w2, v)) = bvv(rrhs) else {
            return Ok(None);
        };
        if v != bv_val(&w2, &Nat::small(1)) {
            return Ok(None);
        }
        let Some(b) = le(rlhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        if !eqv(&b[2], lhs) {
            return Ok(None);
        }
        let proof = app(c(BITVEC_ADD_NEG.get()), &[&w_expr, lhs]);
        Ok(Some(step(lit_bv(d, &w, &Nat::small(0))?, proof)))
    })? {
        return Ok(s);
    }
    // negAdd
    if let Some(s) = try_rule(d, name!("bvAdd.negAdd"), |d| {
        let Some(a) = le(lhs, HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let (llhs, lrhs) = (&a[4], &a[5]);
        let Some((w2, v)) = bvv(lrhs) else {
            return Ok(None);
        };
        if v != bv_val(&w2, &Nat::small(1)) {
            return Ok(None);
        }
        let Some(b) = le(llhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        if !eqv(&b[2], rhs) {
            return Ok(None);
        }
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_NEG_ADD.get()),
            &[&w_expr, rhs],
        );
        Ok(Some(step(lit_bv(d, &w, &Nat::small(0))?, proof)))
    })? {
        return Ok(s);
    }
    // addNegMul
    if let Some(s) = try_rule(d, name!("bvAdd.addNegMul"), |d| {
        let Some((w2, v)) = bvv(rhs) else {
            return Ok(None);
        };
        if v != bv_val(&w2, &Nat::small(1)) {
            return Ok(None);
        }
        let Some(a) = le(lhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        let Some(b) = le(&a[2], HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let (llhs, lrhs) = (&b[4], &b[5]);
        if is_app_of(llhs, HMUL_HMUL.get()) {
            let Some(m) = le(llhs, HMUL_HMUL.get(), 6) else {
                return Ok(None);
            };
            let (lllhs, llrhs) = (&m[4], &m[5]);
            if eqv(lllhs, lrhs) {
                let new_rhs = bv_mk_complement(d, llrhs, &w_expr)?;
                let expr = bv_mk_mul(d, lllhs, &new_rhs, &w_expr)?;
                let proof = app(c(BITVEC_ADD_NEG_MUL_Q_Q.get()), &[&w_expr, lllhs, llrhs]);
                Ok(Some(step(expr, proof)))
            } else if eqv(llrhs, lrhs) {
                let new_lhs = bv_mk_complement(d, lllhs, &w_expr)?;
                let expr = bv_mk_mul(d, &new_lhs, llrhs, &w_expr)?;
                let proof = app(c(BITVEC_ADD_NEG_MUL_Q_Q_Q.get()), &[&w_expr, llrhs, lllhs]);
                Ok(Some(step(expr, proof)))
            } else {
                Ok(None)
            }
        } else if is_app_of(lrhs, HMUL_HMUL.get()) {
            let Some(m) = le(lrhs, HMUL_HMUL.get(), 6) else {
                return Ok(None);
            };
            let (lrlhs, lrrhs) = (&m[4], &m[5]);
            if eqv(llhs, lrlhs) {
                let new_rhs = bv_mk_complement(d, lrrhs, &w_expr)?;
                let expr = bv_mk_mul(d, lrlhs, &new_rhs, &w_expr)?;
                let proof = app(c(BITVEC_ADD_NEG_MUL.get()), &[&w_expr, lrlhs, lrrhs]);
                Ok(Some(step(expr, proof)))
            } else if eqv(llhs, lrrhs) {
                let new_lhs = bv_mk_complement(d, lrlhs, &w_expr)?;
                let expr = bv_mk_mul(d, &new_lhs, lrrhs, &w_expr)?;
                let proof = app(c(BITVEC_ADD_NEG_MUL_Q.get()), &[&w_expr, lrrhs, lrlhs]);
                Ok(Some(step(expr, proof)))
            } else {
                Ok(None)
            }
        } else {
            Ok(None)
        }
    })? {
        return Ok(s);
    }
    // addShiftLeft
    if let Some(s) = try_rule(d, name!("bvAdd.addShiftLeft"), |d| {
        let Some(a) = le(rhs, HSHIFTLEFT_HSHIFTLEFT.get(), 6) else {
            return Ok(None);
        };
        let (rlhs, rrhs) = (&a[4], &a[5]);
        if !eqv(lhs, rrhs) {
            return Ok(None);
        }
        let expr = bv_mk_or(d, lhs, rhs, &w_expr)?;
        let proof = app(
            c(BITVEC_ADD_SHIFTLEFT_EQ_OR_SHIFTLEFT.get()),
            &[&w_expr, lhs, rlhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    // shiftLeftAdd
    if let Some(s) = try_rule(d, name!("bvAdd.shiftLeftAdd"), |d| {
        let Some(a) = le(lhs, HSHIFTLEFT_HSHIFTLEFT.get(), 6) else {
            return Ok(None);
        };
        let (llhs, lrhs) = (&a[4], &a[5]);
        if !eqv(rhs, lrhs) {
            return Ok(None);
        }
        let expr = bv_mk_or(d, lhs, rhs, &w_expr)?;
        let proof = app(
            c(BITVEC_SHIFTLEFT_ADD_EQ_SHIFTLEFT_OR.get()),
            &[&w_expr, rhs, llhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    // appendZeroAddZeroAppend: (x ++ 0#w) + (0#v ++ y) = x ++ y
    if let Some(s) = try_rule(d, name!("bvAdd.appendZeroAddZeroAppend"), |d| {
        let Some(a) = le(lhs, HAPPEND_HAPPEND.get(), 6) else {
            return Ok(None);
        };
        let Some(b) = le(rhs, HAPPEND_HAPPEND.get(), 6) else {
            return Ok(None);
        };
        let (llhs_ty, lrhs_ty, llhs, lrhs) = (&a[0], &a[1], &a[4], &a[5]);
        let (rlhs_ty, rrhs_ty, rlhs, rrhs) = (&b[0], &b[1], &b[4], &b[5]);
        if !eqv(llhs_ty, rlhs_ty) || !eqv(lrhs_ty, rrhs_ty) {
            return Ok(None);
        }
        let Some((lw, lv)) = bvv(lrhs) else {
            return Ok(None);
        };
        if lv != bv_val(&lw, &Nat::small(0)) {
            return Ok(None);
        }
        let Some((rw, rv)) = bvv(rlhs) else {
            return Ok(None);
        };
        if rv != bv_val(&rw, &Nat::small(0)) {
            return Ok(None);
        }
        let Some(wl) = le(llhs_ty, BITVEC.get(), 1) else {
            return Ok(None);
        };
        let Some(wr) = le(lrhs_ty, BITVEC.get(), 1) else {
            return Ok(None);
        };
        let expr = bv_mk_append(d, llhs, rrhs, &wl[0], &wr[0], &w_expr)?;
        let proof = app(
            c(BITVEC_APPEND_ZERO_ADD_ZERO_APPEND.get()),
            &[&wl[0], &wr[0], llhs, rrhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    // zeroAppendAddAppendZero: (0#v ++ y) + (x ++ 0#w) = x ++ y
    if let Some(s) = try_rule(d, name!("bvAdd.zeroAppendAddAppendZero"), |d| {
        let Some(a) = le(lhs, HAPPEND_HAPPEND.get(), 6) else {
            return Ok(None);
        };
        let Some(b) = le(rhs, HAPPEND_HAPPEND.get(), 6) else {
            return Ok(None);
        };
        let (llhs_ty, lrhs_ty, llhs, lrhs) = (&a[0], &a[1], &a[4], &a[5]);
        let (rlhs_ty, rrhs_ty, rlhs, rrhs) = (&b[0], &b[1], &b[4], &b[5]);
        if !eqv(llhs_ty, rlhs_ty) || !eqv(lrhs_ty, rrhs_ty) {
            return Ok(None);
        }
        let Some((lw, lv)) = bvv(llhs) else {
            return Ok(None);
        };
        if lv != bv_val(&lw, &Nat::small(0)) {
            return Ok(None);
        }
        let Some((rw, rv)) = bvv(rrhs) else {
            return Ok(None);
        };
        if rv != bv_val(&rw, &Nat::small(0)) {
            return Ok(None);
        }
        let Some(wl) = le(llhs_ty, BITVEC.get(), 1) else {
            return Ok(None);
        };
        let Some(wr) = le(lrhs_ty, BITVEC.get(), 1) else {
            return Ok(None);
        };
        let expr = bv_mk_append(d, rlhs, lrhs, &wl[0], &wr[0], &w_expr)?;
        let proof = app(
            c(BITVEC_ZERO_APPEND_ADD_APPEND_ZERO.get()),
            &[&wl[0], &wr[0], rlhs, lrhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    Ok(rfl())
}

/// `bvShiftRight α lhs rhs`.
pub fn bv_shift_right(d: &mut SM<'_>, alpha: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = a[0].clone();
    let Some(w) = get_width_q(&w_expr) else {
        return Ok(rfl());
    };
    if eqv(lhs, rhs) {
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_USHIFTRIGHT_SELF.get()),
            &[&w_expr, lhs],
        );
        count_rule(d, name!("bvShiftRight.ushiftRightSelf"));
        return Ok(step(lit_bv(d, &w, &Nat::small(0))?, proof));
    }
    let Some(b) = le(rhs, P_BITVEC_OF_NAT.get(), 2) else {
        return Ok(rfl());
    };
    let (n_expr, k_expr) = (&b[0], &b[1]);
    let Some(n) = get_nat_value(n_expr) else {
        return Ok(rfl());
    };
    let Some(k) = get_nat_value(k_expr) else {
        return Ok(rfl());
    };
    if !crate::env::safe_exponentiation::is_safe_bit_vec_width(&n) {
        return Ok(rfl());
    }
    let amount = lit_nat(d, &k.modulo(&pow2(&n)))?;
    let expr = bv_mk_nat_shift_right(d, lhs, &amount, &w_expr)?;
    let proof = app(
        c(BITVEC_USHIFTRIGHT_OFNAT_EQ.get()),
        &[&w_expr, lhs, n_expr, k_expr],
    );
    count_rule(d, name!("bvShiftRight.ushiftRightOfNat"));
    Ok(step(expr, proof))
}

/// A do-block `match_expr e with` (implicitly `meta := true`): `instantiateMVarsIfMVarApp e`.
fn match_discr(d: &mut SM<'_>, e: &Expr) -> Expr {
    use crate::core::rt::trace::MetaStack;
    use crate::meta::basic::MetaOps;
    if matches!(
        crate::data::vocab::expr::get_app_fn(e).view(),
        ExprView::Mvar { .. }
    ) {
        d.meta_m_mut().instantiate_mvars(e.clone())
    } else {
        e.clone()
    }
}

/// `extractLsb'.isVarValueExtract e`.
fn is_var_value_extract(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Fvar { .. })
        || get_bitvec_value(e).is_some()
        || is_app_of(e, COMPLEMENT_COMPLEMENT.get())
        || is_app_of(e, BITVEC_EXTRACTLSB_Q.get())
}

/// `extractLsb' wExpr startExpr lenExpr targetExpr`.
pub fn extract_lsb_q(
    d: &mut SM<'_>,
    w_expr: &Expr,
    start_expr: &Expr,
    len_expr: &Expr,
    target: &Expr,
) -> Res<R> {
    // tryExtractFull
    let full = (|| {
        let w = get_width_q(w_expr)?;
        let start = get_nat_value(start_expr)?;
        let len = get_nat_value(len_expr)?;
        (start.is_zero() && len == w).then_some(())
    })();
    if full.is_some() {
        let proof = app(c(BITVEC_EXTRACTLSB_Q_EQ_SELF.get()), &[w_expr, target]);
        count_rule(d, name!("bvExtract.full"));
        return Ok(step(target.clone(), proof));
    }
    if !is_nat_value(start_expr) {
        if !(is_nat_value(w_expr) && is_nat_value(len_expr)) {
            return Ok(rfl());
        }
        let shifted = bv_mk_nat_shift_right(d, target, start_expr, w_expr)?;
        let expr = bv_mk_set_width(sym(d), w_expr, len_expr, &shifted)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_EXTRACTLSB_Q_EQ_SETWIDTH_USHIFTRIGHT.get()),
            &[w_expr, target, start_expr, len_expr],
        );
        count_rule(d, name!("bvExtract.symbolicStart"));
        return Ok(step(expr, proof));
    }
    let t = match_discr(d, target);
    if let Some(a) = le(&t, HAND_HAND.get(), 6) {
        let (lhs, rhs) = (&a[4], &a[5]);
        if !(is_var_value_extract(lhs) || is_var_value_extract(rhs)) {
            return Ok(rfl());
        }
        let lhs2 = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, lhs)?;
        let rhs2 = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, rhs)?;
        let expr = bv_mk_and(d, &lhs2, &rhs2, len_expr)?;
        let proof = app(
            c(BITVEC_EXTRACTLSB_Q_AND.get()),
            &[w_expr, lhs, rhs, start_expr, len_expr],
        );
        count_rule(d, name!("bvExtract.and"));
        return Ok(step(expr, proof));
    }
    if let Some(a) = le(&t, HXOR_HXOR.get(), 6) {
        let (lhs, rhs) = (&a[4], &a[5]);
        if !(is_var_value_extract(lhs) || is_var_value_extract(rhs)) {
            return Ok(rfl());
        }
        let lhs2 = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, lhs)?;
        let rhs2 = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, rhs)?;
        let expr = bv_mk_xor(d, &lhs2, &rhs2, len_expr)?;
        let proof = app(
            c(BITVEC_EXTRACTLSB_Q_XOR.get()),
            &[w_expr, lhs, rhs, start_expr, len_expr],
        );
        count_rule(d, name!("bvExtract.xor"));
        return Ok(step(expr, proof));
    }
    let add = le(&t, HADD_HADD.get(), 6);
    let mul = if add.is_none() {
        le(&t, HMUL_HMUL.get(), 6)
    } else {
        None
    };
    if add.is_some() || mul.is_some() {
        let is_add = add.is_some();
        let a = add.or(mul).unwrap_or_default();
        let (lhs, rhs) = (&a[4], &a[5]);
        let Some(start) = get_nat_value(start_expr) else {
            return Ok(rfl());
        };
        let Some(len) = get_nat_value(len_expr) else {
            return Ok(rfl());
        };
        let Some(width) = get_width_q(w_expr) else {
            return Ok(rfl());
        };
        if !(start.is_zero() && len <= width) {
            return Ok(rfl());
        }
        let lhs2 = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, lhs)?;
        let rhs2 = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, rhs)?;
        let expr = if is_add {
            bv_mk_add(d, &lhs2, &rhs2, len_expr)?
        } else {
            bv_mk_mul(d, &lhs2, &rhs2, len_expr)?
        };
        let lemma = if is_add {
            BITVEC_EXTRACTLSB_Q_ADD.get()
        } else {
            BITVEC_EXTRACTLSB_Q_MUL.get()
        };
        let proof = app(
            c(lemma),
            &[
                w_expr,
                len_expr,
                lhs,
                rhs,
                &nat_mk_decide_proof_le(len_expr, w_expr),
            ],
        );
        count_rule(
            d,
            if is_add {
                name!("bvExtract.add")
            } else {
                name!("bvExtract.mul")
            },
        );
        return Ok(step(expr, proof));
    }
    if let Some(a) = le(&t, HAPPEND_HAPPEND.get(), 6) {
        let (lhs_ty, rhs_ty, lhs, rhs) = (&a[0], &a[1], &a[4], &a[5]);
        let Some(lw) = le(lhs_ty, BITVEC.get(), 1) else {
            return Ok(rfl());
        };
        let Some(rw) = le(rhs_ty, BITVEC.get(), 1) else {
            return Ok(rfl());
        };
        let (lhs_w, rhs_w) = (&lw[0], &rw[0]);
        let Some(start) = get_nat_value(start_expr) else {
            return Ok(rfl());
        };
        let Some(len) = get_nat_value(len_expr) else {
            return Ok(rfl());
        };
        let Some(rhs_width) = get_nat_value(rhs_w) else {
            return Ok(rfl());
        };
        if start.add(&len) <= rhs_width {
            let expr = bv_mk_extract_lsb_q(d, rhs_w, start_expr, len_expr, rhs)?;
            let sl = lit_nat(d, &start.add(&len))?;
            let proof = app(
                c(BITVEC_EXTRACTLSB_Q_APPEND_EQ_OF_ADD_LE.get()),
                &[
                    lhs_w,
                    rhs_w,
                    lhs,
                    rhs,
                    start_expr,
                    len_expr,
                    &nat_mk_decide_proof_le(&sl, rhs_w),
                ],
            );
            count_rule(d, name!("bvExtract.append_1"));
            return Ok(step(expr, proof));
        } else if rhs_width <= start {
            let s2 = lit_nat(d, &start.sub(&rhs_width))?;
            let expr = bv_mk_extract_lsb_q(d, lhs_w, &s2, len_expr, lhs)?;
            let proof = app(
                c(BITVEC_EXTRACTLSB_Q_APPEND_EQ_OF_LE.get()),
                &[
                    lhs_w,
                    rhs_w,
                    lhs,
                    rhs,
                    start_expr,
                    len_expr,
                    &nat_mk_decide_proof_le(rhs_w, start_expr),
                ],
            );
            count_rule(d, name!("bvExtract.append_2"));
            return Ok(step(expr, proof));
        } else {
            return Ok(rfl());
        }
    }
    if let Some(a) = le(&t, COMPLEMENT_COMPLEMENT.get(), 3) {
        let inner = &a[2];
        if !is_var_value_extract(inner) {
            return Ok(rfl());
        }
        let Some(initial_width) = get_width_q(w_expr) else {
            return Ok(rfl());
        };
        let Some(start) = get_nat_value(start_expr) else {
            return Ok(rfl());
        };
        let Some(len) = get_nat_value(len_expr) else {
            return Ok(rfl());
        };
        if !(start.add(&len) < initial_width) {
            return Ok(rfl());
        }
        let new_inner = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, inner)?;
        let expr = bv_mk_complement(d, &new_inner, len_expr)?;
        let sum = nat_mk_add(sym(d), start_expr, len_expr)?;
        let lt = nat_mk_decide_proof_lt(&sum, w_expr);
        let proof = app(
            c(BITVEC_EXTRACTLSB_Q_NOT_OF_LT.get()),
            &[w_expr, inner, start_expr, len_expr, &lt],
        );
        count_rule(d, name!("bvExtract.complement"));
        return Ok(step(expr, proof));
    }
    if let Some(a) = le(&t, COND.get(), 4) {
        let (discr, then_e, else_e) = (&a[1], &a[2], &a[3]);
        if !(is_var_value_extract(then_e) || is_var_value_extract(else_e)) {
            return Ok(rfl());
        }
        let then2 = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, then_e)?;
        let else2 = bv_mk_extract_lsb_q(d, w_expr, start_expr, len_expr, else_e)?;
        let new_ty = mk_bit_vec_ty(len_expr);
        let expr = app(cl(COND.get(), &[l1()]), &[&new_ty, discr, &then2, &else2]);
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_EXTRACTLSB_Q_ITE.get()),
            &[w_expr, discr, then_e, else_e, start_expr, len_expr],
        );
        count_rule(d, name!("bvExtract.if"));
        return Ok(step(share(d, expr)?, proof));
    }
    Ok(rfl())
}

/// `bvShiftLeft α lhs rhs`.
pub fn bv_shift_left(d: &mut SM<'_>, alpha: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = a[0].clone();
    let Some(b) = le(rhs, P_BITVEC_OF_NAT.get(), 2) else {
        return Ok(rfl());
    };
    let (n_expr, k_expr) = (&b[0], &b[1]);
    let Some(n) = get_nat_value(n_expr) else {
        return Ok(rfl());
    };
    let Some(k) = get_nat_value(k_expr) else {
        return Ok(rfl());
    };
    if !crate::env::safe_exponentiation::is_safe_bit_vec_width(&n) {
        return Ok(rfl());
    }
    let amount = lit_nat(d, &k.modulo(&pow2(&n)))?;
    let expr = bv_mk_nat_shift_left(d, lhs, &amount, &w_expr)?;
    let proof = app(
        c(BITVEC_SHIFTLEFT_OFNAT_EQ.get()),
        &[&w_expr, lhs, n_expr, k_expr],
    );
    count_rule(d, name!("bvShiftLeft"));
    Ok(step(expr, proof))
}

/// `bvSshiftRight' wExpr vExpr lhs rhs`.
pub fn bv_sshift_right_q(
    d: &mut SM<'_>,
    w_expr: &Expr,
    v_expr: &Expr,
    lhs: &Expr,
    rhs: &Expr,
) -> Res<R> {
    let Some((_, k)) = bvv(rhs) else {
        return Ok(rfl());
    };
    let k_expr = lit_nat(d, &k)?;
    let expr = bv_mk_sshift_right(d, lhs, &k_expr, w_expr)?;
    let proof = app(
        c(BITVEC_SSHIFTRIGHT_Q_OFNAT_EQ_SSHIFTRIGHT.get()),
        &[w_expr, lhs, v_expr, &k_expr],
    );
    count_rule(d, name!("bvSshiftRight'"));
    Ok(step(expr, proof))
}

/// `boolAnd lhs rhs`.
pub fn bool_and(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr) -> Res<R> {
    if eqv(lhs, rhs) {
        count_rule(d, name!("boolAnd.andSelf"));
        return Ok(step(
            lhs.clone(),
            Expr::app(c(BOOL_AND_SELF.get()), lhs.clone()),
        ));
    }
    let is_c = |e: &Expr, n: &Name| le(e, n, 0).is_some();
    // falseAnd, andFalse, andTrue, trueAnd (in the order they run)
    if let Some(s) = try_rule(d, name!("boolAnd.falseAnd"), |d| {
        if !is_c(lhs, BOOL_FALSE_C.get()) {
            return Ok(None);
        }
        let proof = Expr::app(c(BOOL_FALSE_AND.get()), rhs.clone());
        Ok(Some(step(lit_bool(d, false)?, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolAnd.andFalse"), |d| {
        if !is_c(rhs, BOOL_FALSE_C.get()) {
            return Ok(None);
        }
        let proof = Expr::app(c(BOOL_AND_FALSE.get()), lhs.clone());
        Ok(Some(step(lit_bool(d, false)?, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolAnd.andTrue"), |_| {
        if !is_c(rhs, BOOL_TRUE_C.get()) {
            return Ok(None);
        }
        Ok(Some(step(
            lhs.clone(),
            Expr::app(c(BOOL_AND_TRUE.get()), lhs.clone()),
        )))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolAnd.trueAnd"), |_| {
        if !is_c(lhs, BOOL_TRUE_C.get()) {
            return Ok(None);
        }
        Ok(Some(step(
            rhs.clone(),
            Expr::app(c(BOOL_TRUE_AND.get()), rhs.clone()),
        )))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolAnd.andNotSelf"), |d| {
        let Some(a) = le(rhs, BOOL_NOT.get(), 1) else {
            return Ok(None);
        };
        if !eqv(lhs, &a[0]) {
            return Ok(None);
        }
        let proof = Expr::app(c(BOOL_AND_NOT_SELF.get()), lhs.clone());
        Ok(Some(step(lit_bool(d, false)?, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolAnd.notAndSelf"), |d| {
        let Some(a) = le(lhs, BOOL_NOT.get(), 1) else {
            return Ok(None);
        };
        if !eqv(&a[0], rhs) {
            return Ok(None);
        }
        let proof = Expr::app(c(BOOL_NOT_AND_SELF.get()), a[0].clone());
        Ok(Some(step(lit_bool(d, false)?, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolAnd.andSelfLeft"), |d| {
        let Some(a) = le(rhs, BOOL_AND.get(), 2) else {
            return Ok(None);
        };
        let (rlhs, rrhs) = (&a[0], &a[1]);
        if !eqv(lhs, rlhs) {
            return Ok(None);
        }
        let expr = bool_mk_and(sym(d), lhs, rrhs)?;
        Ok(Some(step(
            expr,
            app(c(BOOL_AND_SELF_LEFT.get()), &[lhs, rrhs]),
        )))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolAnd.andSelfRight"), |d| {
        let Some(a) = le(lhs, BOOL_AND.get(), 2) else {
            return Ok(None);
        };
        let (llhs, lrhs) = (&a[0], &a[1]);
        if !eqv(rhs, lrhs) {
            return Ok(None);
        }
        let expr = bool_mk_and(sym(d), llhs, rhs)?;
        Ok(Some(step(
            expr,
            app(c(BOOL_AND_SELF_RIGHT.get()), &[llhs, rhs]),
        )))
    })? {
        return Ok(s);
    }
    Ok(rfl())
}

/// `~~~v` at width `w`.
fn bv_not(w: &Nat, v: &Nat) -> Nat {
    bv_ones(w).sub(&bv_val(w, v))
}

/// `bvBeq wExpr lhs rhs`.
pub fn bv_beq(d: &mut SM<'_>, w_expr: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    if eqv(lhs, rhs) {
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_BEQ_SELF_EQ_TRUE.get()),
            &[w_expr, lhs],
        );
        count_rule(d, name!("bvBeq.beqSelf"));
        return Ok(step(lit_bool(d, true)?, proof));
    }
    let Some(w) = get_width_q(w_expr) else {
        return Ok(rfl());
    };
    let zero = Nat::small(0);
    if let Some(s) = try_rule(d, name!("bvBeq.addInj"), |d| {
        let Some(a) = le(lhs, HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let Some(b) = le(rhs, HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let (llhs, lrhs, rlhs, rrhs) = (&a[4], &a[5], &b[4], &b[5]);
        let (x, y, lemma, args): (&Expr, &Expr, &Name, [&Expr; 3]) = if eqv(lrhs, rrhs) {
            (
                llhs,
                rlhs,
                STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_LEFT_INJ.get(),
                [llhs, rlhs, lrhs],
            )
        } else if eqv(lrhs, rlhs) {
            (
                llhs,
                rrhs,
                STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_LEFT_INJ_Q.get(),
                [llhs, rrhs, lrhs],
            )
        } else if eqv(llhs, rlhs) {
            (
                lrhs,
                rrhs,
                STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_RIGHT_INJ.get(),
                [lrhs, rrhs, llhs],
            )
        } else if eqv(llhs, rrhs) {
            (
                lrhs,
                rlhs,
                STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_RIGHT_INJ_Q.get(),
                [lrhs, rlhs, llhs],
            )
        } else {
            return Ok(None);
        };
        let expr = bv_mk_beq(d, x, y, w_expr)?;
        let proof = app(c(lemma), &[w_expr, args[0], args[1], args[2]]);
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvBeq.notEqComm"), |d| {
        let Some((w2, rv)) = bvv(rhs) else {
            return Ok(None);
        };
        let Some(a) = le(lhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        let inner_lhs = &a[2];
        let nv = lit_bv(d, &w2, &bv_not(&w2, &rv))?;
        let we = lit_nat(d, &w2)?;
        let expr = bv_mk_beq(d, inner_lhs, &nv, &we)?;
        let we2 = lit_nat(d, &w2)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_NOT_EQ_COMM.get()),
            &[&we2, inner_lhs, rhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvBeq.notEqComm'"), |d| {
        let Some((w2, lv)) = bvv(lhs) else {
            return Ok(None);
        };
        let Some(a) = le(rhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
            return Ok(None);
        };
        let inner_rhs = &a[2];
        let nv = lit_bv(d, &w2, &bv_not(&w2, &lv))?;
        let we = lit_nat(d, &w2)?;
        let expr = bv_mk_beq(d, inner_rhs, &nv, &we)?;
        let we2 = lit_nat(d, &w2)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_NOT_EQ_COMM_Q.get()),
            &[&we2, lhs, inner_rhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvBeq.andEqAllOnes"), |d| {
        let Some((w2, rv)) = bvv(rhs) else {
            return Ok(None);
        };
        if bv_ones(&w2) != rv {
            return Ok(None);
        }
        let Some(a) = le(lhs, HAND_HAND.get(), 6) else {
            return Ok(None);
        };
        let (llhs, lrhs) = (&a[4], &a[5]);
        let we = lit_nat(d, &w2)?;
        let new_lhs = bv_mk_beq(d, llhs, rhs, &we)?;
        let we = lit_nat(d, &w2)?;
        let new_rhs = bv_mk_beq(d, lrhs, rhs, &we)?;
        let expr = bool_mk_and(sym(d), &new_lhs, &new_rhs)?;
        let we = lit_nat(d, &w2)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_AND_EQ_ALLONES.get()),
            &[&we, llhs, lrhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvBeq.allOnesEqAnd"), |d| {
        let Some((w2, lv)) = bvv(lhs) else {
            return Ok(None);
        };
        if bv_ones(&w2) != lv {
            return Ok(None);
        }
        let Some(a) = le(rhs, HAND_HAND.get(), 6) else {
            return Ok(None);
        };
        let (rlhs, rrhs) = (&a[4], &a[5]);
        let we = lit_nat(d, &w2)?;
        let new_lhs = bv_mk_beq(d, rlhs, lhs, &we)?;
        let we = lit_nat(d, &w2)?;
        let new_rhs = bv_mk_beq(d, rrhs, lhs, &we)?;
        let expr = bool_mk_and(sym(d), &new_lhs, &new_rhs)?;
        let we = lit_nat(d, &w2)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ALLONES_EQ_AND.get()),
            &[&we, rlhs, rrhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    // The four `c + x == k` forms: (rule, sum side is lhs, constant inside the sum is its lhs).
    for (rule, sum_is_lhs, const_first) in [
        (name!("bvBeq.addConstBeqConst"), true, false),
        (name!("bvBeq.constAddBeqConst"), true, true),
        (name!("bvBeq.constBeqAddConstBeq"), false, false),
        (name!("bvBeq.constBeqConstAddBeq"), false, true),
    ] {
        if let Some(s) = try_rule(d, rule, |d| {
            let (sum, other) = if sum_is_lhs { (lhs, rhs) } else { (rhs, lhs) };
            let Some(a) = le(sum, HADD_HADD.get(), 6) else {
                return Ok(None);
            };
            let (sl, sr) = (&a[4], &a[5]);
            let (k, x) = if const_first { (sl, sr) } else { (sr, sl) };
            let Some((_, kv)) = bvv(k) else {
                return Ok(None);
            };
            let Some((w2, ov)) = bvv(other) else {
                return Ok(None);
            };
            let we = lit_nat(d, &w2)?;
            let diff = bv_mk_sub(d, other, k, &we)?;
            let expr = bv_mk_beq(d, x, &diff, &we)?;
            let proof = match (sum_is_lhs, const_first) {
                (true, false) => {
                    let (a1, a2) = (lit_nat(d, &kv)?, lit_nat(d, &ov)?);
                    app(
                        c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_ADD_CONST_BEQ_CONST.get()),
                        &[&we, &a1, &a2, x],
                    )
                }
                (true, true) => {
                    let a1 = lit_nat(d, &kv)?;
                    let a2 = lit_nat(d, &ov)?;
                    app(
                        c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_CONST_ADD_BEQ_CONST.get()),
                        &[&we, &a1, x, &a2],
                    )
                }
                (false, false) => {
                    let a1 = lit_nat(d, &ov)?;
                    let a2 = lit_nat(d, &kv)?;
                    app(
                        c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_CONST_BEQ_ADD_CONST_BEQ.get()),
                        &[&we, &a1, x, &a2],
                    )
                }
                (false, true) => {
                    let (a1, a2) = (lit_nat(d, &ov)?, lit_nat(d, &kv)?);
                    app(
                        c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_CONST_BEQ_CONST_ADD_BEQ.get()),
                        &[&we, &a1, &a2, x],
                    )
                }
            };
            Ok(Some(step(expr, proof)))
        })? {
            return Ok(s);
        }
    }
    // addLeftEqSelf, addRightEqSelf, selfEqAddRight, selfEqAddLeft
    if let Some(s) = try_rule(d, name!("bvBeq.addLeftEqSelf"), |d| {
        let Some(a) = le(lhs, HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let (llhs, lrhs) = (&a[4], &a[5]);
        if !eqv(lrhs, rhs) {
            return Ok(None);
        }
        let z = lit_bv(d, &w, &zero)?;
        let expr = bv_mk_beq(d, llhs, &z, w_expr)?;
        let we = lit_nat(d, &w)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_LEFT_EQ_SELF.get()),
            &[&we, llhs, lrhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvBeq.addRightEqSelf"), |d| {
        let Some(a) = le(lhs, HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let (llhs, lrhs) = (&a[4], &a[5]);
        if !eqv(llhs, rhs) {
            return Ok(None);
        }
        let z = lit_bv(d, &w, &zero)?;
        let expr = bv_mk_beq(d, lrhs, &z, w_expr)?;
        let we = lit_nat(d, &w)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_ADD_RIGHT_EQ_SELF.get()),
            &[&we, llhs, lrhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvBeq.selfEqAddRight"), |d| {
        let Some(a) = le(rhs, HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let (rlhs, rrhs) = (&a[4], &a[5]);
        if !eqv(rlhs, lhs) {
            return Ok(None);
        }
        let z = lit_bv(d, &w, &zero)?;
        let expr = bv_mk_beq(d, rrhs, &z, w_expr)?;
        let we = lit_nat(d, &w)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_SELF_EQ_ADD_RIGHT.get()),
            &[&we, rlhs, rrhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvBeq.selfEqAddLeft"), |d| {
        let Some(a) = le(rhs, HADD_HADD.get(), 6) else {
            return Ok(None);
        };
        let (rlhs, rrhs) = (&a[4], &a[5]);
        if !eqv(rrhs, lhs) {
            return Ok(None);
        }
        let z = lit_bv(d, &w, &zero)?;
        let expr = bv_mk_beq(d, rlhs, &z, w_expr)?;
        let we = lit_nat(d, &w)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_FRONTEND_NORMALIZE_BITVEC_SELF_EQ_ADD_LEFT.get()),
            &[&we, rrhs, rlhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    // beqNotIte: x == ~~~(cond c x y) and its mirror notIteBeq.
    for (rule, ite_on_rhs) in [
        (name!("bvBeq.beqNotIte"), true),
        (name!("bvBeq.notIteBeq"), false),
    ] {
        if let Some(s) = try_rule(d, rule, |d| {
            if w.is_zero() {
                return Ok(None);
            }
            let (ite_side, other) = if ite_on_rhs { (rhs, lhs) } else { (lhs, rhs) };
            let Some(a) = le(ite_side, COMPLEMENT_COMPLEMENT.get(), 3) else {
                return Ok(None);
            };
            let Some(b) = le(&a[2], COND.get(), 4) else {
                return Ok(None);
            };
            let (cc, then_e, else_e) = (&b[1], &b[2], &b[3]);
            let w_pred = lit_nat(d, &w.sub(&Nat::small(1)))?;
            let (keep, negated, first_branch) = if eqv(then_e, other) {
                (else_e, true, true)
            } else if eqv(else_e, other) {
                (then_e, false, false)
            } else {
                return Ok(None);
            };
            let not_b = bv_mk_complement(d, keep, w_expr)?;
            let cond_part = if negated {
                bool_mk_not(sym(d), cc)?
            } else {
                cc.clone()
            };
            let beq = if ite_on_rhs {
                bv_mk_beq(d, other, &not_b, w_expr)?
            } else {
                bv_mk_beq(d, &not_b, other, w_expr)?
            };
            let expr = bool_mk_and(sym(d), &cond_part, &beq)?;
            let lemma = match (ite_on_rhs, first_branch) {
                (true, true) => STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_BEQ_NOT_ITE.get(),
                (true, false) => STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_BEQ_NOT_ITE_Q.get(),
                (false, true) => STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_NOT_ITE_BEQ.get(),
                (false, false) => STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_NOT_ITE_BEQ_Q.get(),
            };
            let proof = app(c(lemma), &[&w_pred, other, keep, cc]);
            Ok(Some(step(expr, proof)))
        })? {
            return Ok(s);
        }
    }
    Ok(rfl())
}

/// `boolBeq lhs rhs`.
pub fn bool_beq(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr) -> Res<R> {
    if eqv(lhs, rhs) {
        let proof = Expr::app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_BEQ_SELF_EQ_TRUE.get()),
            lhs.clone(),
        );
        count_rule(d, name!("boolBeq.beqSelf"));
        return Ok(step(lit_bool(d, true)?, proof));
    }
    if let Some(s) = try_rule(d, name!("boolBeq.notSelf"), |d| {
        let Some(a) = le(rhs, BOOL_NOT.get(), 1) else {
            return Ok(None);
        };
        if !eqv(lhs, &a[0]) {
            return Ok(None);
        }
        let proof = Expr::app(c(BOOL_BEQ_NOT_SELF.get()), lhs.clone());
        Ok(Some(step(lit_bool(d, false)?, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolBeq.selfNot"), |d| {
        let Some(a) = le(lhs, BOOL_NOT.get(), 1) else {
            return Ok(None);
        };
        if !eqv(&a[0], rhs) {
            return Ok(None);
        }
        let proof = Expr::app(c(BOOL_NOT_BEQ_SELF.get()), a[0].clone());
        Ok(Some(step(lit_bool(d, false)?, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolBeq.selfLeft"), |_| {
        let Some(a) = le(rhs, BEQ_BEQ.get(), 4) else {
            return Ok(None);
        };
        let (rlhs, rrhs) = (&a[2], &a[3]);
        if !eqv(lhs, rlhs) {
            return Ok(None);
        }
        Ok(Some(step(
            rrhs.clone(),
            app(c(BOOL_BEQ_SELF_LEFT.get()), &[lhs, rrhs]),
        )))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("boolBeq.selfRight"), |_| {
        let Some(a) = le(lhs, BEQ_BEQ.get(), 4) else {
            return Ok(None);
        };
        let (llhs, lrhs) = (&a[2], &a[3]);
        if !eqv(rhs, lrhs) {
            return Ok(None);
        }
        Ok(Some(step(
            llhs.clone(),
            app(c(BOOL_BEQ_SELF_RIGHT.get()), &[llhs, rhs]),
        )))
    })? {
        return Ok(s);
    }
    Ok(rfl())
}

/// `bvCast nExpr mExpr hExpr targetExpr`.
pub fn bv_cast(
    d: &mut SM<'_>,
    n_expr: &Expr,
    m_expr: &Expr,
    h_expr: &Expr,
    target: &Expr,
) -> Res<R> {
    let Some(n) = get_nat_value(n_expr) else {
        return Ok(rfl());
    };
    let Some(m) = get_nat_value(m_expr) else {
        return Ok(rfl());
    };
    if n != m {
        return Ok(rfl());
    }
    let proof = app(c(BITVEC_CAST_EQ.get()), &[n_expr, h_expr, target]);
    count_rule(d, name!("bvCast"));
    Ok(step(target.clone(), proof))
}

/// `boolOr lhs rhs`: `!(!lhs && !rhs)`.
pub fn bool_or(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let new_lhs = bool_mk_not(sym(d), lhs)?;
    let new_rhs = bool_mk_not(sym(d), rhs)?;
    let and = bool_mk_and(sym(d), &new_lhs, &new_rhs)?;
    let expr = bool_mk_not(sym(d), &and)?;
    let proof = app(
        c(STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_OR_ELIM.get()),
        &[lhs, rhs],
    );
    count_rule(d, name!("boolOr"));
    Ok(step(expr, proof))
}

/// `bvOr α lhs rhs`: `~~~(~~~lhs &&& ~~~rhs)`.
pub fn bv_or(d: &mut SM<'_>, alpha: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = &a[0];
    let new_lhs = bv_mk_complement(d, lhs, w_expr)?;
    let new_rhs = bv_mk_complement(d, rhs, w_expr)?;
    let and = bv_mk_and(d, &new_lhs, &new_rhs, w_expr)?;
    let expr = bv_mk_complement(d, &and, w_expr)?;
    let proof = app(
        c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_OR_ELIM.get()),
        &[w_expr, lhs, rhs],
    );
    count_rule(d, name!("bvOr"));
    Ok(step(expr, proof))
}

/// `bvSub α lhs rhs`: `lhs + -rhs`.
pub fn bv_sub(d: &mut SM<'_>, alpha: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = &a[0];
    let new_rhs = bv_mk_neg(d, rhs, w_expr)?;
    let expr = bv_mk_add(d, lhs, &new_rhs, w_expr)?;
    let proof = app(c(BITVEC_SUB_EQ_ADD_NEG.get()), &[w_expr, lhs, rhs]);
    count_rule(d, name!("bvSub"));
    Ok(step(expr, proof))
}

/// `ult wExpr lhs rhs`.
pub fn ult(d: &mut SM<'_>, w_expr: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    if eqv(lhs, rhs) {
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_LT_IRREFL.get()),
            &[w_expr, lhs],
        );
        count_rule(d, name!("ult.ultSelf"));
        return Ok(step_done(lit_bool(d, false)?, proof));
    }
    if let Some(s) = try_rule(d, name!("ult.maxUlt"), |d| {
        let Some((w, lv)) = bvv(lhs) else {
            return Ok(None);
        };
        if lv == bv_ones(&w) {
            let we = lit_nat(d, &w)?;
            let proof = app(
                c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_MAX_ULT_Q.get()),
                &[&we, rhs],
            );
            Ok(Some(step(lit_bool(d, false)?, proof)))
        } else {
            Ok(None)
        }
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("ult.lt_allOnes"), |d| {
        let Some((w, rv)) = bvv(rhs) else {
            return Ok(None);
        };
        if rv != bv_ones(&w) {
            return Ok(None);
        }
        let ones = lit_bv(d, &w, &bv_ones(&w))?;
        let beq = bv_mk_beq(d, lhs, &ones, w_expr)?;
        let expr = bool_mk_not(sym(d), &beq)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_ULT_MAX_Q.get()),
            &[w_expr, lhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    Ok(rfl())
}

/// `condSimplify e α c thenExpr elseExpr`.
pub fn cond_simplify(
    d: &mut SM<'_>,
    e: &Expr,
    alpha: &Expr,
    cc: &Expr,
    then_e: &Expr,
    else_e: &Expr,
) -> Res<R> {
    let f = crate::data::vocab::expr::get_app_fn_prime(e);
    let lvls: Vec<Level> = crate::data::vocab::expr::const_levels_bang(&f)
        .iter()
        .cloned()
        .collect();
    let [lvl] = lvls.as_slice() else {
        return Ok(rfl());
    };
    let lvl = lvl.clone();
    if eqv(then_e, else_e) {
        let proof = app(cl(BOOL_COND_SELF.get(), &[lvl]), &[alpha, cc, then_e]);
        count_rule(d, name!("condSimplify.condSelf"));
        return Ok(step(then_e.clone(), proof));
    }
    let cond_c = |l: &Level| cl(COND.get(), &[l.clone()]);
    // iteThenIte
    if let Some(s) = try_rule(d, name!("condSimplify.iteThenIte"), |d| {
        let Some(a) = le(then_e, COND.get(), 4) else {
            return Ok(None);
        };
        let (c2, t_then, t_else) = (&a[1], &a[2], &a[3]);
        if !eqv(cc, c2) {
            return Ok(None);
        }
        let expr = app(cond_c(&lvl), &[alpha, cc, t_then, else_e]);
        let proof = app(
            cl(
                STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_LEFT.get(),
                &[lvl.clone()],
            ),
            &[alpha, cc, t_then, t_else, else_e],
        );
        Ok(Some(step(share(d, expr)?, proof)))
    })? {
        return Ok(s);
    }
    // iteElseIte
    if let Some(s) = try_rule(d, name!("condSimplify.iteElseIte"), |d| {
        let Some(a) = le(else_e, COND.get(), 4) else {
            return Ok(None);
        };
        let (c2, e_then, e_else) = (&a[1], &a[2], &a[3]);
        if !eqv(cc, c2) {
            return Ok(None);
        }
        let expr = app(cond_c(&lvl), &[alpha, cc, then_e, e_else]);
        let proof = app(
            cl(
                STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_RIGHT.get(),
                &[lvl.clone()],
            ),
            &[alpha, cc, then_e, e_then, e_else],
        );
        Ok(Some(step(share(d, expr)?, proof)))
    })? {
        return Ok(s);
    }
    // iteThenIte'
    if let Some(s) = try_rule(d, name!("condSimplify.iteThenIte'"), |d| {
        let Some(a) = le(then_e, COND.get(), 4) else {
            return Ok(None);
        };
        let (c2, t_then, t_else) = (&a[1], &a[2], &a[3]);
        if !eqv(t_then, else_e) {
            return Ok(None);
        }
        let not_c2 = bool_mk_not(sym(d), c2)?;
        let and = bool_mk_and(sym(d), cc, &not_c2)?;
        let expr = app(cond_c(&lvl), &[alpha, &and, t_else, else_e]);
        let proof = app(
            cl(
                STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_LEFT_Q.get(),
                &[lvl.clone()],
            ),
            &[alpha, cc, c2, t_then, t_else],
        );
        Ok(Some(step(share(d, expr)?, proof)))
    })? {
        return Ok(s);
    }
    // iteElseIte'
    if let Some(s) = try_rule(d, name!("condSimplify.iteElseIte'"), |d| {
        let Some(a) = le(else_e, COND.get(), 4) else {
            return Ok(None);
        };
        let (c2, e_then, e_else) = (&a[1], &a[2], &a[3]);
        if !eqv(then_e, e_then) {
            return Ok(None);
        }
        let not_c = bool_mk_not(sym(d), cc)?;
        let not_c2 = bool_mk_not(sym(d), c2)?;
        let and = bool_mk_and(sym(d), &not_c, &not_c2)?;
        let expr = app(cond_c(&lvl), &[alpha, &and, e_else, then_e]);
        let proof = app(
            cl(
                STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_RIGHT_Q.get(),
                &[lvl.clone()],
            ),
            &[alpha, cc, c2, then_e, e_else],
        );
        Ok(Some(step(share(d, expr)?, proof)))
    })? {
        return Ok(s);
    }
    // iteThenIte''
    if let Some(s) = try_rule(d, name!("condSimplify.iteThenIte''"), |d| {
        let Some(a) = le(then_e, COND.get(), 4) else {
            return Ok(None);
        };
        let (c2, t_then, t_else) = (&a[1], &a[2], &a[3]);
        if !eqv(t_else, else_e) {
            return Ok(None);
        }
        let and = bool_mk_and(sym(d), cc, c2)?;
        let expr = app(cond_c(&lvl), &[alpha, &and, t_then, else_e]);
        let proof = app(
            cl(
                STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_LEFT_Q_Q.get(),
                &[lvl.clone()],
            ),
            &[alpha, cc, c2, t_else, t_then],
        );
        Ok(Some(step(share(d, expr)?, proof)))
    })? {
        return Ok(s);
    }
    // iteElseIte''
    if let Some(s) = try_rule(d, name!("condSimplify.iteElseIte''"), |d| {
        let Some(a) = le(else_e, COND.get(), 4) else {
            return Ok(None);
        };
        let (c2, e_then, e_else) = (&a[1], &a[2], &a[3]);
        if !eqv(then_e, e_else) {
            return Ok(None);
        }
        let not_c = bool_mk_not(sym(d), cc)?;
        let and = bool_mk_and(sym(d), &not_c, c2)?;
        let expr = app(cond_c(&lvl), &[alpha, &and, e_then, then_e]);
        let proof = app(
            cl(
                STD_TACTIC_BVDECIDE_NORMALIZE_BOOL_ITE_ITE_RIGHT_Q_Q.get(),
                &[lvl.clone()],
            ),
            &[alpha, cc, c2, then_e, e_then],
        );
        Ok(Some(step(share(d, expr)?, proof)))
    })? {
        return Ok(s);
    }
    Ok(rfl())
}

/// `boolEqToBeq lhs rhs`: `(lhs = rhs) = ((lhs == rhs) = true)` unless `rhs` is `true`.
pub fn bool_eq_to_beq(d: &mut SM<'_>, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let r = match_discr(d, rhs);
    if le(&r, BOOL_TRUE_C.get(), 0).is_some() {
        return Ok(rfl());
    }
    use crate::core::rt::trace::MetaStack;
    let beq_app = crate::meta::app_builder::exports::mk_app_m(
        d.meta_m_mut(),
        BEQ_BEQ.get().clone(),
        LArray::from_vec(vec![lhs.clone(), rhs.clone()]),
    )?;
    let t = lit_bool(d, true)?;
    let expr = app(cl(EQ.get(), &[l1()]), &[&c(BOOL.get()), &beq_app, &t]);
    let proof = app(c(BOOL_EQ_TO_BEQ.get()), &[lhs, rhs]);
    count_rule(d, name!("boolEqToBeq"));
    Ok(step(share(d, expr)?, proof))
}

/// `propAtom e`: a propositional atom `p` (a free variable of type `Prop`) as the `Bool` atom
/// `Bool.ofProp p = true`.
pub fn prop_atom(d: &mut SM<'_>, e: &Expr) -> Res<R> {
    use crate::core::rt::trace::MetaStack;
    let ExprView::Fvar { fvar_id } = e.view() else {
        unreachable!("propAtom: a free variable")
    };
    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(d.meta_m_mut(), fvar_id.clone())?;
    if !crate::data::vocab::expr::is_prop(&ty) {
        return Ok(rfl());
    }
    let of_prop = Expr::app(c(BOOL_OF_PROP.get()), e.clone());
    let tt = lit_bool(d, true)?;
    let expr = app(cl(EQ.get(), &[l1()]), &[&c(BOOL.get()), &of_prop, &tt]);
    let proof = Expr::app(c(BOOL_EQ_OF_PROP_EQ_TRUE.get()), e.clone());
    count_rule(d, name!("propAtom"));
    Ok(step(share(d, expr)?, proof))
}

/// `bvNeg α val`: `-val = ~~~val + 1` for a non-literal `val`.
pub fn bv_neg(d: &mut SM<'_>, alpha: &Expr, val: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = &a[0];
    let Some(w) = get_width_q(w_expr) else {
        return Ok(rfl());
    };
    if get_bitvec_value(val).is_some() {
        return Ok(rfl());
    }
    let we = lit_nat(d, &w)?;
    let proof = app(c(BITVEC_NEG_EQ_NOT_ADD.get()), &[&we, val]);
    let not = bv_mk_complement(d, val, w_expr)?;
    let one = lit_bv(d, &w, &Nat::small(1))?;
    let expr = bv_mk_add(d, &not, &one, w_expr)?;
    count_rule(d, name!("bvNeg"));
    Ok(step(expr, proof))
}

/// `Nat.log2Exact n`: the `k` with `2^k = n`.
pub fn nat_log2_exact(n: &Nat) -> Option<Nat> {
    if n.is_zero() {
        return None;
    }
    let k = n.log2();
    (pow2(&k) == *n).then_some(k)
}

/// `bvUdiv α lhs rhs`: division by a power of two as a shift.
pub fn bv_udiv(d: &mut SM<'_>, alpha: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    if le(alpha, BITVEC.get(), 1).is_none() {
        return Ok(rfl());
    }
    let Some((w, n)) = bvv(rhs) else {
        return Ok(rfl());
    };
    let Some(k) = nat_log2_exact(&n) else {
        return Ok(rfl());
    };
    if k >= w {
        return Ok(rfl());
    }
    let w_expr = lit_nat(d, &w)?;
    let k_expr = lit_nat(d, &k)?;
    let n_expr = lit_nat(d, &n)?;
    let new = bv_mk_nat_shift_right(d, lhs, &k_expr, &w_expr)?;
    let two = lit_nat(d, &Nat::small(2))?;
    let pow = nat_mk_pow(sym(d), &two, &k_expr)?;
    let hk = nat_mk_decide_proof_eq(&pow, &n_expr);
    let hlt = nat_mk_decide_proof_lt(&k_expr, &w_expr);
    let proof = app(
        c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_UDIV_OFNAT_EQ_OF_LT.get()),
        &[&w_expr, lhs, &n_expr, &k_expr, &hk, &hlt],
    );
    count_rule(d, name!("bvUdiv"));
    Ok(step(new, proof))
}

/// `isTwoPow x` for `x : BitVec w`: the `k < w` with `1#w <<< k = x`, for a nonzero `x`.
pub fn is_two_pow(w: &Nat, x: &Nat) -> Option<Nat> {
    if x.is_zero() {
        return None;
    }
    let mut counter = Nat::small(0);
    while counter < *w {
        let attempt = bv_val(w, &Nat::small(1).shiftl(&counter));
        if attempt == *x {
            return Some(counter);
        }
        counter = counter.add(&Nat::small(1));
    }
    None
}

/// `bvMul α lhs rhs`.
pub fn bv_mul(d: &mut SM<'_>, alpha: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = &a[0];
    if let Some(s) = try_rule(d, name!("bvMul.onesMul"), |d| {
        let Some((w2, lv)) = bvv(lhs) else {
            return Ok(None);
        };
        if lv != bv_ones(&w2) {
            return Ok(None);
        }
        let expr = bv_mk_neg(d, rhs, w_expr)?;
        Ok(Some(step(
            expr,
            app(c(BITVEC_ONES_MUL.get()), &[w_expr, rhs]),
        )))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvMul.mulOnes"), |d| {
        let Some((w2, rv)) = bvv(rhs) else {
            return Ok(None);
        };
        if rv != bv_ones(&w2) {
            return Ok(None);
        }
        let expr = bv_mk_neg(d, lhs, w_expr)?;
        Ok(Some(step(
            expr,
            app(c(BITVEC_MUL_ONES.get()), &[w_expr, lhs]),
        )))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvMul.twoPowMul"), |d| {
        let Some((w2, lv)) = bvv(lhs) else {
            return Ok(None);
        };
        let Some(pow) = is_two_pow(&w2, &lv) else {
            return Ok(None);
        };
        let pow_expr = lit_nat(d, &pow)?;
        let expr = bv_mk_nat_shift_left(d, rhs, &pow_expr, w_expr)?;
        Ok(Some(step(
            expr,
            app(
                c(BITVEC_TWOPOW_MUL_EQ_SHIFTLEFT.get()),
                &[w_expr, rhs, &pow_expr],
            ),
        )))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvMul.mulTwoPow"), |d| {
        let Some((w2, rv)) = bvv(rhs) else {
            return Ok(None);
        };
        let Some(pow) = is_two_pow(&w2, &rv) else {
            return Ok(None);
        };
        let pow_expr = lit_nat(d, &pow)?;
        let expr = bv_mk_nat_shift_left(d, lhs, &pow_expr, w_expr)?;
        Ok(Some(step(
            expr,
            app(
                c(BITVEC_MUL_TWOPOW_EQ_SHIFTLEFT.get()),
                &[w_expr, lhs, &pow_expr],
            ),
        )))
    })? {
        return Ok(s);
    }
    Ok(rfl())
}

/// `clampShiftAmount wExpr rhsExpr w`: the amount's width `v := w.log2 + 1`, the clamped amount
/// `BitVec.ofNatClamp v rhsExpr` and a proof of `w < 2 ^ v`.
pub fn clamp_shift_amount(
    d: &mut SM<'_>,
    w_expr: &Expr,
    rhs_expr: &Expr,
    w: &Nat,
) -> Res<(Expr, Expr, Expr)> {
    let v_expr = lit_nat(d, &w.log2().add(&Nat::small(1)))?;
    let clamped = bv_mk_of_nat_clamp(sym(d), &v_expr, rhs_expr)?;
    let two = lit_nat(d, &Nat::small(2))?;
    let pow = nat_mk_pow(sym(d), &two, &v_expr)?;
    let h = nat_mk_decide_proof_lt(w_expr, &pow);
    Ok((v_expr, clamped, h))
}

/// `isBitVecToNat e`.
pub fn is_bit_vec_to_nat(e: &Expr) -> bool {
    is_app_of(e, BITVEC_TONAT.get())
}

/// `bvShiftRightNat α lhsExpr rhsExpr`.
pub fn bv_shift_right_nat(d: &mut SM<'_>, alpha: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = &a[0];
    let Some(w) = get_width_q(w_expr) else {
        return Ok(rfl());
    };
    match get_nat_value(rhs) {
        Some(r) => {
            if r < w {
                let zero = lit_bv(d, &r, &Nat::small(0))?;
                let new_len = w.sub(&r);
                let new_len_expr = lit_nat(d, &new_len)?;
                let extract = bv_mk_extract_lsb_q(d, w_expr, rhs, &new_len_expr, lhs)?;
                let re = lit_nat(d, &r)?;
                let total = lit_nat(d, &new_len.add(&r))?;
                let expr = bv_mk_append(d, &zero, &extract, &re, &new_len_expr, &total)?;
                let expr = bv_mk_cast(sym(d), w_expr, &expr)?;
                let h = nat_mk_decide_proof_lt(rhs, w_expr);
                let proof = app(
                    c(BITVEC_USHIFTRIGHT_EQ_EXTRACTLSB_Q_OF_LT.get()),
                    &[w_expr, lhs, rhs, &h],
                );
                count_rule(d, name!("bvShiftRightNat.extract"));
                Ok(step(expr, proof))
            } else {
                let expr = lit_bv(d, &w, &Nat::small(0))?;
                let h = nat_mk_decide_proof_le(w_expr, rhs);
                let proof = app(c(BITVEC_USHIFTRIGHT_EQ_ZERO.get()), &[w_expr, lhs, rhs, &h]);
                count_rule(d, name!("bvShiftRightNat.zero"));
                Ok(step_done(expr, proof))
            }
        }
        None => {
            if is_bit_vec_to_nat(rhs) {
                return Ok(rfl());
            }
            let (v_expr, clamped, h) = clamp_shift_amount(d, w_expr, rhs, &w)?;
            let expr = bv_mk_bv_shift_right(sym(d), lhs, &clamped, w_expr, &v_expr)?;
            let proof = app(
                c(BITVEC_USHIFTRIGHT_EQ_USHIFTRIGHT_OFNATCLAMP.get()),
                &[w_expr, rhs, &v_expr, lhs, &h],
            );
            count_rule(d, name!("bvShiftRightNat.clamp"));
            Ok(step(expr, proof))
        }
    }
}

/// `bvShiftLeftNat α lhsExpr rhsExpr`.
pub fn bv_shift_left_nat(d: &mut SM<'_>, alpha: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let w_expr = &a[0];
    let Some(w) = get_width_q(w_expr) else {
        return Ok(rfl());
    };
    match get_nat_value(rhs) {
        Some(r) => {
            if r < w {
                let zero = lit_bv(d, &r, &Nat::small(0))?;
                let new_len = w.sub(&r);
                let new_len_expr = lit_nat(d, &new_len)?;
                let z = lit_nat(d, &Nat::small(0))?;
                let extract = bv_mk_extract_lsb_q(d, w_expr, &z, &new_len_expr, lhs)?;
                let re = lit_nat(d, &r)?;
                let total = lit_nat(d, &new_len.add(&r))?;
                let expr = bv_mk_append(d, &extract, &zero, &new_len_expr, &re, &total)?;
                let expr = bv_mk_cast(sym(d), w_expr, &expr)?;
                let h = nat_mk_decide_proof_lt(rhs, w_expr);
                let proof = app(
                    c(BITVEC_SHIFTLEFT_EQ_CONCAT_OF_LT.get()),
                    &[w_expr, lhs, rhs, &h],
                );
                count_rule(d, name!("bvShiftLeftNat.concat"));
                Ok(step(expr, proof))
            } else {
                let expr = lit_bv(d, &w, &Nat::small(0))?;
                let h = nat_mk_decide_proof_le(w_expr, rhs);
                let proof = app(c(BITVEC_SHIFTLEFT_EQ_ZERO.get()), &[w_expr, lhs, rhs, &h]);
                count_rule(d, name!("bvShiftLeftNat.zero"));
                Ok(step_done(expr, proof))
            }
        }
        None => {
            if is_bit_vec_to_nat(rhs) {
                return Ok(rfl());
            }
            let (v_expr, clamped, h) = clamp_shift_amount(d, w_expr, rhs, &w)?;
            let expr = bv_mk_bv_shift_left(sym(d), lhs, &clamped, w_expr, &v_expr)?;
            let proof = app(
                c(BITVEC_SHIFTLEFT_EQ_SHIFTLEFT_OFNATCLAMP.get()),
                &[w_expr, rhs, &v_expr, lhs, &h],
            );
            count_rule(d, name!("bvShiftLeftNat.clamp"));
            Ok(step(expr, proof))
        }
    }
}

/// `bvSshiftRightNat wExpr lhsExpr rhsExpr`.
pub fn bv_sshift_right_nat(d: &mut SM<'_>, w_expr: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    if is_nat_value(rhs) || is_bit_vec_to_nat(rhs) {
        return Ok(rfl());
    }
    let Some(w) = get_width_q(w_expr) else {
        return Ok(rfl());
    };
    let (v_expr, clamped, h) = clamp_shift_amount(d, w_expr, rhs, &w)?;
    let expr = bv_mk_sshift_right_q(sym(d), lhs, &clamped, w_expr, &v_expr)?;
    let proof = app(
        c(BITVEC_SSHIFTRIGHT_EQ_SSHIFTRIGHT_Q_OFNATCLAMP.get()),
        &[w_expr, rhs, &v_expr, lhs, &h],
    );
    count_rule(d, name!("bvSshiftRightNat.clamp"));
    Ok(step(expr, proof))
}

/// `mkEqRefl e` (MetaM's, compiled).
fn mk_eq_refl(d: &mut SM<'_>, e: &Expr) -> Res<Expr> {
    use crate::core::rt::trace::MetaStack;
    crate::meta::app_builder::exports::mk_eq_refl(d.meta_m_mut(), e.clone())
}

/// `bvAppend α β lhs rhs`.
pub fn bv_append(d: &mut SM<'_>, alpha: &Expr, beta: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let Some(a) = le(alpha, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let Some(b) = le(beta, BITVEC.get(), 1) else {
        return Ok(rfl());
    };
    let (wlhs, wrhs) = (&a[0], &b[0]);
    // concatExtract and concatNotExtract: adjacent extracts of one value.
    for (rule, negated) in [
        (name!("bvAppend.concatExtract"), false),
        (name!("bvAppend.concatNotExtract"), true),
    ] {
        if let Some(s) = try_rule(d, rule, |d| {
            let (l, r) = if negated {
                let Some(x) = le(lhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
                    return Ok(None);
                };
                let Some(y) = le(rhs, COMPLEMENT_COMPLEMENT.get(), 3) else {
                    return Ok(None);
                };
                (x[2].clone(), y[2].clone())
            } else {
                (lhs.clone(), rhs.clone())
            };
            let Some(x) = le(&l, BITVEC_EXTRACTLSB_Q.get(), 4) else {
                return Ok(None);
            };
            let (w_expr, lstart_expr, llen_expr, lhs_val) = (&x[0], &x[1], &x[2], &x[3]);
            let Some(lstart) = get_nat_value(lstart_expr) else {
                return Ok(None);
            };
            let Some(llen) = get_nat_value(llen_expr) else {
                return Ok(None);
            };
            let Some(y) = le(&r, BITVEC_EXTRACTLSB_Q.get(), 4) else {
                return Ok(None);
            };
            let (rstart_expr, rlen_expr, rhs_val) = (&y[1], &y[2], &y[3]);
            let Some(rstart) = get_nat_value(rstart_expr) else {
                return Ok(None);
            };
            let Some(rlen) = get_nat_value(rlen_expr) else {
                return Ok(None);
            };
            if !eqv(lhs_val, rhs_val) {
                return Ok(None);
            }
            if lstart != rstart.add(&rlen) {
                return Ok(None);
            }
            let new_len_expr = lit_nat(d, &llen.add(&rlen))?;
            let extract = bv_mk_extract_lsb_q(d, w_expr, rstart_expr, &new_len_expr, lhs_val)?;
            // v4.37: the negated extract is cast back to its width (`BitVec.mkCast`, shared).
            let expr = if negated {
                let not = bv_mk_complement(d, &extract, &new_len_expr)?;
                bv_mk_cast(sym(d), &new_len_expr, &not)?
            } else {
                extract
            };
            let lemma = if negated {
                BITVEC_NOT_EXTRACTLSB_Q_APPEND_NOT_EXTRACTLSB_Q_EQ_NOT_EXTRACTLSB_Q.get()
            } else {
                BITVEC_EXTRACTLSB_Q_APPEND_EXTRACTLSB_Q_EQ_EXTRACTLSB_Q.get()
            };
            let refl = mk_eq_refl(d, lstart_expr)?;
            let proof = app(
                c(lemma),
                &[
                    w_expr,
                    lstart_expr,
                    rstart_expr,
                    rlen_expr,
                    llen_expr,
                    lhs_val,
                    &refl,
                ],
            );
            let expr = if negated { expr } else { share(d, expr)? };
            Ok(Some(step(expr, proof)))
        })? {
            return Ok(s);
        }
    }
    if let Some(s) = try_rule(d, name!("bvAppend.appendConstLeft"), |d| {
        let Some(x) = le(lhs, P_BITVEC_OF_NAT.get(), 2) else {
            return Ok(None);
        };
        let a_lit = &x[1];
        let Some(y) = le(rhs, HAPPEND_HAPPEND.get(), 6) else {
            return Ok(None);
        };
        let (rlhs_ty, rrhs_ty, rlhs, rrhs) = (&y[0], &y[1], &y[4], &y[5]);
        let Some(w2) = le(rlhs_ty, BITVEC.get(), 1) else {
            return Ok(None);
        };
        let Some(w3) = le(rrhs_ty, BITVEC.get(), 1) else {
            return Ok(None);
        };
        let (w2_expr, w3_expr) = (&w2[0], &w3[0]);
        let Some(z) = le(rlhs, P_BITVEC_OF_NAT.get(), 2) else {
            return Ok(None);
        };
        let b_lit = &z[1];
        let Some(w1) = get_nat_value(wlhs) else {
            return Ok(None);
        };
        let Some(w2) = get_nat_value(w2_expr) else {
            return Ok(None);
        };
        let Some(w3) = get_nat_value(w3_expr) else {
            return Ok(None);
        };
        let w1w2 = lit_nat(d, &w1.add(&w2))?;
        let inner1 = bv_mk_append(d, lhs, rlhs, wlhs, w2_expr, &w1w2)?;
        let res_width = lit_nat(d, &w1.add(&w2).add(&w3))?;
        let expr = bv_mk_append(d, &inner1, rrhs, &w1w2, w3_expr, &res_width)?;
        let expr = bv_mk_cast(sym(d), &res_width, &expr)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_APPEND_CONST_LEFT.get()),
            &[w3_expr, wlhs, a_lit, w2_expr, b_lit, rrhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvAppend.appendConstRight"), |d| {
        let Some(x) = le(rhs, P_BITVEC_OF_NAT.get(), 2) else {
            return Ok(None);
        };
        let c_lit = &x[1];
        let Some(y) = le(lhs, HAPPEND_HAPPEND.get(), 6) else {
            return Ok(None);
        };
        let (llhs_ty, lrhs_ty, llhs, lrhs) = (&y[0], &y[1], &y[4], &y[5]);
        let Some(w1) = le(llhs_ty, BITVEC.get(), 1) else {
            return Ok(None);
        };
        let Some(w2) = le(lrhs_ty, BITVEC.get(), 1) else {
            return Ok(None);
        };
        let (w1_expr, w2_expr) = (&w1[0], &w2[0]);
        let Some(z) = le(lrhs, P_BITVEC_OF_NAT.get(), 2) else {
            return Ok(None);
        };
        let b_lit = &z[1];
        let Some(w1) = get_nat_value(w1_expr) else {
            return Ok(None);
        };
        let Some(w2) = get_nat_value(w2_expr) else {
            return Ok(None);
        };
        let Some(w3) = get_nat_value(wrhs) else {
            return Ok(None);
        };
        let w2w3 = lit_nat(d, &w2.add(&w3))?;
        let inner1 = bv_mk_append(d, lrhs, rhs, w2_expr, wrhs, &w2w3)?;
        let res_width = lit_nat(d, &w1.add(&w2).add(&w3))?;
        let expr = bv_mk_append(d, llhs, &inner1, w1_expr, &w2w3, &res_width)?;
        let expr = bv_mk_cast(sym(d), &res_width, &expr)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_APPEND_CONST_RIGHT.get()),
            &[w1_expr, w2_expr, b_lit, wrhs, c_lit, llhs],
        );
        Ok(Some(step(expr, proof)))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvAppend.appendZeroWidth"), |_| {
        if get_nat_value(wrhs).is_none_or(|v| !v.is_zero()) {
            return Ok(None);
        }
        Ok(Some(step(
            lhs.clone(),
            app(c(BITVEC_APPEND_ZERO_WIDTH.get()), &[wlhs, lhs, rhs]),
        )))
    })? {
        return Ok(s);
    }
    if let Some(s) = try_rule(d, name!("bvAppend.zeroWidthAppend"), |d| {
        if get_nat_value(wlhs).is_none_or(|v| !v.is_zero()) {
            return Ok(None);
        }
        if get_nat_value(wrhs).is_none() {
            return Ok(None);
        }
        let expr = bv_mk_cast(sym(d), wrhs, rhs)?;
        Ok(Some(step(
            expr,
            app(c(BITVEC_ZERO_WIDTH_APPEND.get()), &[wrhs, lhs, rhs]),
        )))
    })? {
        return Ok(s);
    }
    Ok(rfl())
}

/// `setWidth oldWidthExpr newWidthExpr targetExpr`.
pub fn set_width(d: &mut SM<'_>, old_expr: &Expr, new_expr: &Expr, target: &Expr) -> Res<R> {
    let Some(old) = get_nat_value(old_expr) else {
        return Ok(rfl());
    };
    let Some(new) = get_nat_value(new_expr) else {
        return Ok(rfl());
    };
    if new <= old {
        let z = lit_nat(d, &Nat::small(0))?;
        let expr = bv_mk_extract_lsb_q(d, old_expr, &z, new_expr, target)?;
        let proof = app(
            c(BITVEC_SETWIDTH_EQ_EXTRACTLSB_Q.get()),
            &[
                old_expr,
                target,
                new_expr,
                &nat_mk_decide_proof_le(new_expr, old_expr),
            ],
        );
        count_rule(d, name!("setWidth.extract"));
        Ok(step(expr, proof))
    } else {
        let final_width = new.sub(&old);
        let lhs = lit_bv(d, &final_width, &Nat::small(0))?;
        let fw = lit_nat(d, &final_width)?;
        let total = lit_nat(d, &final_width.add(&old))?;
        let expr = bv_mk_append(d, &lhs, target, &fw, old_expr, &total)?;
        let expr = bv_mk_cast(sym(d), new_expr, &expr)?;
        let proof = app(
            c(BITVEC_SETWIDTH_EQ_APPEND.get()),
            &[
                old_expr,
                target,
                new_expr,
                &nat_mk_decide_proof_le(old_expr, new_expr),
            ],
        );
        count_rule(d, name!("setWidth.append"));
        Ok(step(expr, proof))
    }
}

/// `signExtend oldWidthExpr newWidthExpr targetExpr`.
pub fn sign_extend(d: &mut SM<'_>, old_expr: &Expr, new_expr: &Expr, target: &Expr) -> Res<R> {
    let Some(old) = get_nat_value(old_expr) else {
        return Ok(rfl());
    };
    let Some(new) = get_nat_value(new_expr) else {
        return Ok(rfl());
    };
    if new <= old {
        let z = lit_nat(d, &Nat::small(0))?;
        let expr = bv_mk_extract_lsb_q(d, old_expr, &z, new_expr, target)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_SIGNEXTEND_ELIM_Q.get()),
            &[
                old_expr,
                target,
                new_expr,
                &nat_mk_decide_proof_le(new_expr, old_expr),
            ],
        );
        count_rule(d, name!("signExtend.extract"));
        Ok(step(expr, proof))
    } else {
        let msb = bv_mk_msb(d, target, old_expr)?;
        let final_width = new.sub(&old);
        let fw = lit_nat(d, &final_width)?;
        let ones = lit_bv(d, &final_width, &bv_ones(&final_width))?;
        let zero = lit_bv(d, &final_width, &Nat::small(0))?;
        let lhs = app(
            cl(COND.get(), &[l1()]),
            &[&mk_bit_vec_ty(&fw), &msb, &ones, &zero],
        );
        let total = lit_nat(d, &final_width.add(&old))?;
        let expr = bv_mk_append(d, &lhs, target, &fw, old_expr, &total)?;
        let expr = bv_mk_cast(sym(d), new_expr, &expr)?;
        let proof = app(
            c(STD_TACTIC_BVDECIDE_NORMALIZE_BITVEC_SIGNEXTEND_ELIM.get()),
            &[
                old_expr,
                target,
                new_expr,
                &nat_mk_decide_proof_le(old_expr, new_expr),
            ],
        );
        count_rule(d, name!("signExtend.append"));
        Ok(step(expr, proof))
    }
}

/// `rewriteSimproc.go e`: the rule for `e`'s head.
pub fn rewrite_simproc_go(d: &mut SM<'_>, e: &Expr) -> Res<R> {
    let t = match_discr(d, e);
    let arm = |n: &Name, k: usize| le(&t, n, k);
    if let Some(a) = arm(BEQ_BEQ.get(), 4) {
        let alpha = match_discr(d, &a[0]);
        if le(&alpha, BOOL.get(), 0).is_some() {
            return bool_beq(d, &a[2], &a[3]);
        }
        if let Some(w) = le(&alpha, BITVEC.get(), 1) {
            return bv_beq(d, &w[0], &a[2], &a[3]);
        }
        return Ok(rfl());
    }
    if let Some(a) = arm(HAND_HAND.get(), 6) {
        return bv_and(d, &a[0], &a[4], &a[5]);
    }
    if let Some(a) = arm(HADD_HADD.get(), 6) {
        return bv_add(d, &a[0], &a[4], &a[5]);
    }
    if let Some(a) = arm(HSUB_HSUB.get(), 6) {
        return bv_sub(d, &a[0], &a[4], &a[5]);
    }
    if let Some(a) = arm(HOR_HOR.get(), 6) {
        return bv_or(d, &a[0], &a[4], &a[5]);
    }
    if let Some(a) = arm(NEG_NEG.get(), 3) {
        return bv_neg(d, &a[0], &a[2]);
    }
    if let Some(a) = arm(HSHIFTRIGHT_HSHIFTRIGHT.get(), 6) {
        let beta = match_discr(d, &a[1]);
        if le(&beta, BITVEC.get(), 1).is_some() {
            return bv_shift_right(d, &a[0], &a[4], &a[5]);
        }
        if le(&beta, NAT.get(), 0).is_some() {
            return bv_shift_right_nat(d, &a[0], &a[4], &a[5]);
        }
        return Ok(rfl());
    }
    if let Some(a) = arm(HSHIFTLEFT_HSHIFTLEFT.get(), 6) {
        let beta = match_discr(d, &a[1]);
        if le(&beta, BITVEC.get(), 1).is_some() {
            return bv_shift_left(d, &a[0], &a[4], &a[5]);
        }
        if le(&beta, NAT.get(), 0).is_some() {
            return bv_shift_left_nat(d, &a[0], &a[4], &a[5]);
        }
        return Ok(rfl());
    }
    if let Some(a) = arm(HMUL_HMUL.get(), 6) {
        return bv_mul(d, &a[0], &a[4], &a[5]);
    }
    if let Some(a) = arm(P_HDIV.get(), 6) {
        return bv_udiv(d, &a[0], &a[4], &a[5]);
    }
    if let Some(a) = arm(HAPPEND_HAPPEND.get(), 6) {
        return bv_append(d, &a[0], &a[1], &a[4], &a[5]);
    }
    if let Some(a) = arm(BITVEC_SSHIFTRIGHT_Q.get(), 4) {
        return bv_sshift_right_q(d, &a[0], &a[1], &a[2], &a[3]);
    }
    if let Some(a) = arm(BITVEC_SSHIFTRIGHT.get(), 3) {
        return bv_sshift_right_nat(d, &a[0], &a[1], &a[2]);
    }
    if let Some(a) = arm(BITVEC_EXTRACTLSB_Q.get(), 4) {
        return extract_lsb_q(d, &a[0], &a[1], &a[2], &a[3]);
    }
    if let Some(a) = arm(P_BITVEC_CAST.get(), 4) {
        return bv_cast(d, &a[0], &a[1], &a[2], &a[3]);
    }
    if let Some(a) = arm(P_BITVEC_ULT.get(), 3) {
        return ult(d, &a[0], &a[1], &a[2]);
    }
    if let Some(a) = arm(P_BITVEC_SIGN_EXTEND.get(), 3) {
        return sign_extend(d, &a[0], &a[1], &a[2]);
    }
    if let Some(a) = arm(BITVEC_SETWIDTH.get(), 3) {
        return set_width(d, &a[0], &a[1], &a[2]);
    }
    if let Some(a) = arm(BOOL_AND.get(), 2) {
        return bool_and(d, &a[0], &a[1]);
    }
    if let Some(a) = arm(P_BOOL_OR.get(), 2) {
        return bool_or(d, &a[0], &a[1]);
    }
    if let Some(a) = arm(COND.get(), 4) {
        return cond_simplify(d, e, &a[0], &a[1], &a[2], &a[3]);
    }
    if let Some(a) = arm(EQ.get(), 3) {
        let alpha = match_discr(d, &a[0]);
        if le(&alpha, BOOL.get(), 0).is_some() {
            return bool_eq_to_beq(d, &a[1], &a[2]);
        }
        return Ok(rfl());
    }
    if matches!(e.view(), ExprView::Fvar { .. }) {
        return prop_atom(d, e);
    }
    Ok(rfl())
}

/// `rewriteDsimproc e`: a bitvector `OfNat.ofNat` literal as `BitVec.ofNat`.
pub fn rewrite_dsimproc(
    d: &mut DSimpM<'_>,
    e: &Expr,
) -> Res<lean_types::lean::meta::sym::d_simp::d_simp_m::Result> {
    use crate::core::rt::trace::MetaStack;
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DR, ResultApi as DRApi};
    let t = if matches!(
        crate::data::vocab::expr::get_app_fn(e).view(),
        ExprView::Mvar { .. }
    ) {
        d.meta_m_mut().instantiate_mvars(e.clone())
    } else {
        e.clone()
    };
    if le(&t, OF_NAT_OF_NAT.get(), 3).is_none() {
        return Ok(DR::rfl(false));
    }
    let Some((w, v)) = bvv(e) else {
        return Ok(DR::rfl(false));
    };
    let lit = app(c(BITVEC_OF_NAT_LIT.get()), &[&nat_lit(&w), &nat_lit(&v)]);
    let s = d.inner_mut().inner_mut();
    Ok(DR::step(crate::sym::sym_m::share(s, lit)?, false))
}

// ----- C entries (the compiled signatures' argument forms)

/// `countRule rule`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.countRule", monad = SimprocM, boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_count_rule(d: &mut SM<'_>, rule: Name) -> Res<()> {
    count_rule_name(d, rule);
    Ok(())
}

/// `mkBitVecTy wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.mkBitVecTy"
)]
pub fn entry_mk_bit_vec_ty(w: Expr) -> Expr {
    mk_bit_vec_ty(&w)
}

/// `mkDecideProofWith p inst`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.mkDecideProofWith"
)]
pub fn entry_mk_decide_proof_with(p: Expr, inst: Expr) -> Expr {
    mk_decide_proof_with(&p, &inst)
}

macro_rules! sm_entries {
    ($($(#[$entry_lean:meta])* $entry:ident => $f:ident($($a:ident),*);)*) => {
        $(
            #[doc = concat!("The C entry of [`", stringify!($f), "`].")]
            $(#[$entry_lean])* pub fn $entry(d: &mut SM<'_>, $($a: Expr),*) -> Res<Expr> {
                $f(d, $(&$a),*)
            }
        )*
    };
}

sm_entries! {
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkComplement", monad = SimprocM, boxed, red_arg(x0, x1, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)] entry_bv_mk_complement => bv_mk_complement(e, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkNeg", monad = SimprocM, boxed, red_arg(x0, x1, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)] entry_bv_mk_neg => bv_mk_neg(e, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkOr", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_or => bv_mk_or(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkAnd", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_and => bv_mk_and(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkXor", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_xor => bv_mk_xor(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkAdd", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_add => bv_mk_add(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkSub", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_sub => bv_mk_sub(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkMul", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_mul => bv_mk_mul(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkAppend", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3, x4, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)] entry_bv_mk_append => bv_mk_append(lhs, rhs, wl, wr, wres);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkNatShiftRight", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_nat_shift_right => bv_mk_nat_shift_right(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkNatShiftLeft", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_nat_shift_left => bv_mk_nat_shift_left(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkBEq", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_beq => bv_mk_beq(lhs, rhs, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkExtractLsb'", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3, x4 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_bv_mk_extract_lsb_q => bv_mk_extract_lsb_q(w, start, len, target);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkSshiftRight", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_mk_sshift_right => bv_mk_sshift_right(e, s, w);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkMsb", monad = SimprocM, boxed, red_arg(x0, x1, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)] entry_bv_mk_msb => bv_mk_msb(e, w);
}

macro_rules! sym_entries {
    ($($(#[$entry_lean:meta])* $entry:ident => $f:ident($($a:ident),*);)*) => {
        $(
            #[doc = concat!("The C entry of [`", stringify!($f), "`].")]
            $(#[$entry_lean])* pub fn $entry(s: &mut SymM<'_>, $($a: Expr),*) -> Res<Expr> {
                $f(s, $(&$a),*)
            }
        )*
    };
}

sym_entries! {
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkBvShiftRight", boxed)] entry_bv_mk_bv_shift_right => bv_mk_bv_shift_right(lhs, rhs, w, v);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkBvShiftLeft", boxed)] entry_bv_mk_bv_shift_left => bv_mk_bv_shift_left(lhs, rhs, w, v);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkSshiftRight'", boxed)] entry_bv_mk_sshift_right_q => bv_mk_sshift_right_q(lhs, rhs, w, v);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkOfNatClamp", boxed)] entry_bv_mk_of_nat_clamp => bv_mk_of_nat_clamp(v, n);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkSetWidth", boxed)] entry_bv_mk_set_width => bv_mk_set_width(old, new, target);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Bool.mkNot", boxed)] entry_bool_mk_not => bool_mk_not(e);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Bool.mkAnd", boxed)] entry_bool_mk_and => bool_mk_and(lhs, rhs);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkPow", boxed)] entry_nat_mk_pow => nat_mk_pow(lhs, rhs);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkAdd", boxed)] entry_nat_mk_add => nat_mk_add(lhs, rhs);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkCast", boxed)] entry_bv_mk_cast => bv_mk_cast(w, target);
}

/// `getWidth? wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.getWidth?",
    boxed
)]
pub fn entry_get_width_q(w_expr: &Expr) -> lean_types::Option<Nat> {
    lean_types::Option::from_option(get_width_q(w_expr))
}

/// `Nat.mkDecideProofEq lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkDecideProofEq"
)]
pub fn entry_nat_mk_decide_proof_eq(lhs: Expr, rhs: Expr) -> Expr {
    nat_mk_decide_proof_eq(&lhs, &rhs)
}

/// `Nat.mkDecideProofLt lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkDecideProofLt"
)]
pub fn entry_nat_mk_decide_proof_lt(lhs: Expr, rhs: Expr) -> Expr {
    nat_mk_decide_proof_lt(&lhs, &rhs)
}

/// `Nat.mkDecideProofLe lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkDecideProofLe"
)]
pub fn entry_nat_mk_decide_proof_le(lhs: Expr, rhs: Expr) -> Expr {
    nat_mk_decide_proof_le(&lhs, &rhs)
}

/// An argument of a rule's C entry, owned or borrowed as v4.37's IR takes it.
trait RuleArg {
    fn expr(&self) -> &Expr;
}

impl RuleArg for Expr {
    fn expr(&self) -> &Expr {
        self
    }
}

impl RuleArg for &Expr {
    fn expr(&self) -> &Expr {
        self
    }
}

macro_rules! rule_entries {
    ($($(#[$entry_lean:meta])* $entry:ident => $f:ident($($a:ident : $t:ty),*);)*) => {
        $(
            #[doc = concat!("The C entry of [`", stringify!($f), "`].")]
            $(#[$entry_lean])* pub fn $entry(d: &mut SM<'_>, $($a: $t),*) -> Res<R> {
                $f(d, $(RuleArg::expr(&$a)),*)
            }
        )*
    };
}

rule_entries! {
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvAnd", monad = SimprocM, boxed)] entry_bv_and => bv_and(ty: &Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvAdd", monad = SimprocM, boxed)] entry_bv_add => bv_add(ty: &Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvShiftRight", monad = SimprocM, boxed, red_arg(x0 borrowed, x1, x2 borrowed, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_shift_right => bv_shift_right(alpha: &Expr, lhs: Expr, rhs: &Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.extractLsb'", monad = SimprocM, boxed)] entry_extract_lsb_q => extract_lsb_q(w: Expr, start: Expr, len: Expr, target: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvShiftLeft", monad = SimprocM, boxed, red_arg(x0 borrowed, x1, x2 borrowed, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_shift_left => bv_shift_left(alpha: &Expr, lhs: Expr, rhs: &Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvSshiftRight'", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x4 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)] entry_bv_sshift_right_q => bv_sshift_right_q(w: Expr, v: Expr, lhs: Expr, rhs: &Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.boolAnd", monad = SimprocM, boxed)] entry_bool_and => bool_and(lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvBeq", monad = SimprocM, boxed)] entry_bv_beq => bv_beq(w: Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.boolBeq", monad = SimprocM, boxed)] entry_bool_beq => bool_beq(lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvCast", monad = SimprocM, boxed, red_arg(x0, x1 borrowed, x2, x3, x4 borrowed, void), red_arg_boxed)] entry_bv_cast => bv_cast(n: Expr, m: &Expr, h: Expr, target: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.boolOr", monad = SimprocM, boxed, red_arg(x0, x1, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)] entry_bool_or => bool_or(lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvOr", monad = SimprocM, boxed, red_arg(x0 borrowed, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_or => bv_or(alpha: &Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvSub", monad = SimprocM, boxed, red_arg(x0 borrowed, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_sub => bv_sub(alpha: &Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.ult", monad = SimprocM, boxed)] entry_ult => ult(w: Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.boolEqToBeq", monad = SimprocM, boxed, red_arg(x0, x1, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)] entry_bool_eq_to_beq => bool_eq_to_beq(lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvNeg", monad = SimprocM, boxed, red_arg(x0 borrowed, x1, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)] entry_bv_neg => bv_neg(alpha: &Expr, val: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.propAtom", monad = SimprocM, boxed, red_arg(x0, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)] entry_prop_atom => prop_atom(e: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvUdiv", monad = SimprocM, boxed, red_arg(x0 borrowed, x1, x2 borrowed, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_udiv => bv_udiv(alpha: &Expr, lhs: Expr, rhs: &Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvMul", monad = SimprocM, boxed)] entry_bv_mul => bv_mul(alpha: &Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvShiftRightNat", monad = SimprocM, boxed, red_arg(x0 borrowed, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_shift_right_nat => bv_shift_right_nat(alpha: &Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvShiftLeftNat", monad = SimprocM, boxed, red_arg(x0 borrowed, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_shift_left_nat => bv_shift_left_nat(alpha: &Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvSshiftRightNat", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_bv_sshift_right_nat => bv_sshift_right_nat(w: Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bvAppend", monad = SimprocM, boxed)] entry_bv_append => bv_append(alpha: &Expr, beta: &Expr, lhs: Expr, rhs: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.setWidth", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_set_width => set_width(old: Expr, new: Expr, target: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.signExtend", monad = SimprocM, boxed, red_arg(x0, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)] entry_sign_extend => sign_extend(old: Expr, new: Expr, target: Expr);
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.rewriteSimproc.go", monad = SimprocM, boxed)] entry_rewrite_simproc_go => rewrite_simproc_go(e: Expr);
}

/// `Nat.log2Exact n`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.log2Exact",
    boxed
)]
pub fn entry_nat_log2_exact(n: &Nat) -> lean_types::Option<Nat> {
    match nat_log2_exact(n) {
        Some(k) => lean_types::Option::some(k),
        None => lean_types::Option::none(),
    }
}

/// `isTwoPow x` (`x : BitVec w`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.isTwoPow",
    boxed
)]
pub fn entry_is_two_pow(w: &Nat, x: &lean_types::init::prelude::BitVec) -> lean_types::Option<Nat> {
    match is_two_pow(w, x.to_fin().val()) {
        Some(k) => lean_types::Option::some(k),
        None => lean_types::Option::none(),
    }
}

/// `clampShiftAmount wExpr rhsExpr w`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.clampShiftAmount", monad = SimprocM, boxed, red_arg(x0, x1, x2 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_clamp_shift_amount(
    d: &mut SM<'_>,
    w_expr: Expr,
    rhs_expr: Expr,
    w: &Nat,
) -> Res<lean_types::Prod<Expr, lean_types::Prod<Expr, Expr>>> {
    let (v, c2, h) = clamp_shift_amount(d, &w_expr, &rhs_expr, w)?;
    Ok(lean_types::Prod::new(v, lean_types::Prod::new(c2, h)))
}

/// `rewriteDsimproc e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.rewriteDsimproc", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_rewrite_dsimproc(
    d: &mut DSimpM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::sym::d_simp::d_simp_m::Result> {
    rewrite_dsimproc(d, &e)
}

/// `condSimplify e α c thenExpr elseExpr`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.condSimplify", monad = SimprocM, boxed)]
pub fn entry_cond_simplify(
    d: &mut SM<'_>,
    e: &Expr,
    alpha: Expr,
    cc: Expr,
    then_e: Expr,
    else_e: Expr,
) -> Res<R> {
    cond_simplify(d, e, &alpha, &cc, &then_e, &else_e)
}

/// `rewriteSimproc cache e`: `rewriteSimproc.go e` over the cache's reference (`SimprocM`'s
/// state), so that the operator cache and the rule counts persist across the simproc's calls.
pub fn rewrite_simproc(
    d: &mut lean_types::monad::SimpM<'_>,
    cache: &lean_obj::monad::LeanRef<
        lean_types::lean::meta::tactic::bv_decide::normalize::simproc::OpCache,
    >,
    e: &Expr,
) -> Res<R> {
    use lean_obj::monad::MonadHandle;
    cache.with_layer(d.reborrow(), |sm| rewrite_simproc_go(&mut sm.reborrow(), e))
}

/// `rewriteSimproc cache e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.rewriteSimproc", boxed)]
pub fn entry_rewrite_simproc(
    d: &mut lean_types::monad::SimpM<'_>,
    cache: &lean_types::init::system::st::Ref<
        Obj,
        lean_types::lean::meta::tactic::bv_decide::normalize::simproc::OpCache,
    >,
    e: Expr,
) -> Res<R> {
    let cache = lean_obj::monad::LeanRef::new(cache.clone().into_obj()).expect("an ST.Ref");
    rewrite_simproc(d, &cache, &e)
}
