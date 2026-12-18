//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean` (Copyright (c)
//! 2025 Lean FRO, LLC, Apache 2.0): the simprocs of the `bv_normalize` simp set
//! (`builtin_simproc [bv_normalize]`: Meta.Simp simprocs on `SimpM`, registered into
//! `builtinBVNormalizeSimprocsRef`) and the term builders they share. The module's declarations
//! are not `public`, so their compiled names carry its private prefix.
//!
//! `let_expr` and a term-level `match_expr` match `cleanupAnnotations e` structurally
//! ([`app_args`]); the two `match_expr` `do` elements (in `extractLsb'` and `eqToBEq`) match
//! `instantiateMVarsIfMVarApp e`, as the compiled code does.

use crate::meta::basic::MetaM;
use crate::meta::expr_match::safe::app_args;
use crate::meta::lit_values::{bit_vec_of_nat, get_bit_vec_value_q, get_nat_value_q};
use crate::simp::runtime::{SimpM, SimpOps as _};
use crate::simp::types::{R, mk_result};
use lean_obj::{Nat, Obj};
use lean_types::List;
use lean_types::init::prelude::{BitVec, Fin, Name};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::simp::types::{ResultApi as _, Step, StepApi as _};
use lean_types::prelude::*;

crate::static_name! {
    N_BITVEC = "BitVec";
    N_BOOL = "Bool";
    N_NAT = "Nat";
    N_EQ = "Eq";
    N_EQ_REFL = "Eq.refl";
    N_TRUE = "True";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
    N_BOOL_AND = "Bool.and";
    N_BOOL_OR = "Bool.or";
    N_BOOL_NOT = "Bool.not";
    N_BEQ = "BEq.beq";
    N_COND = "cond";
    N_DECIDE = "Decidable.decide";
    N_OF_DECIDE_EQ_TRUE = "of_decide_eq_true";
    N_INST_DECIDABLE_EQ_NAT = "instDecidableEqNat";
    N_LT = "LT.lt";
    N_LE = "LE.le";
    N_INST_LT_NAT = "instLTNat";
    N_INST_LE_NAT = "instLENat";
    N_NAT_DEC_LT = "Nat.decLt";
    N_NAT_DEC_LE = "Nat.decLe";
    N_HPOW = "HPow.hPow";
    N_INST_HPOW = "instHPow";
    N_INST_POW_NAT = "instPowNat";
    N_INST_NAT_POW_NAT = "instNatPowNat";
    N_INST_HADD = "instHAdd";
    N_INST_ADD_NAT = "instAddNat";
    N_INST_HAND = "instHAndOfAndOp";
    N_INST_HOR = "instHOrOfOrOp";
    N_INST_HXOR = "instHXorOfXorOp";
    N_INST_HSUB = "instHSub";
    N_INST_HMUL = "instHMul";
    N_INST_BEQ_OF_DEC_EQ = "instBEqOfDecidableEq";
    N_INST_DEC_EQ_BITVEC = "instDecidableEqBitVec";
    N_BV_INST_COMPLEMENT = "BitVec.instComplement";
    N_BV_INST_NEG = "BitVec.instNeg";
    N_BV_INST_OR = "BitVec.instOrOp";
    N_BV_INST_AND = "BitVec.instAndOp";
    N_BV_INST_XOR = "BitVec.instXorOp";
    N_BV_INST_ADD = "BitVec.instAdd";
    N_BV_INST_SUB = "BitVec.instSub";
    N_BV_INST_MUL = "BitVec.instMul";
    N_BV_INST_APPEND = "BitVec.instHAppendHAddNat";
    N_BV_INST_SHR_NAT = "BitVec.instHShiftRightNat";
    N_BV_INST_SHL_NAT = "BitVec.instHShiftLeftNat";
    N_COMPLEMENT = "Complement.complement";
    N_NEG = "Neg.neg";
    N_HAND = "HAnd.hAnd";
    N_HOR = "HOr.hOr";
    N_HXOR = "HXor.hXor";
    N_HADD = "HAdd.hAdd";
    N_HSUB = "HSub.hSub";
    N_HMUL = "HMul.hMul";
    N_HDIV = "HDiv.hDiv";
    N_HAPPEND = "HAppend.hAppend";
    N_HSHR = "HShiftRight.hShiftRight";
    N_HSHL = "HShiftLeft.hShiftLeft";
    N_BV_OF_NAT = "BitVec.ofNat";
    N_BV_EXTRACT = "BitVec.extractLsb'";
    N_BV_CAST = "BitVec.cast";
    N_BV_MSB = "BitVec.msb";
    N_BV_SSHIFT_RIGHT = "BitVec.sshiftRight";
    N_BV_SSHIFT_RIGHT_Q = "BitVec.sshiftRight'";
    N_BV_ULT = "BitVec.ult";
    N_BV_SET_WIDTH = "BitVec.setWidth";
    N_BV_SIGN_EXTEND = "BitVec.signExtend";
    // the theorems of the proofs, as the compiled code names them
    T_AND_SELF = "BitVec.and_self";
    T_AND_CONTRA = "Std.Tactic.BVDecide.Normalize.BitVec.and_contra";
    T_AND_CONTRA_Q = "Std.Tactic.BVDecide.Normalize.BitVec.and_contra'";
    T_ADD_SAME = "Std.Tactic.BVDecide.Normalize.BitVec.add_same";
    T_NOT_ADD = "Std.Tactic.BVDecide.Normalize.BitVec.not_add";
    T_ADD_NOT = "Std.Tactic.BVDecide.Normalize.BitVec.add_not";
    T_ADD_NEG = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg";
    T_NEG_ADD = "Std.Tactic.BVDecide.Normalize.BitVec.neg_add";
    T_ADD_NEG_MUL = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg_mul";
    T_ADD_NEG_MUL_1 = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg_mul'";
    T_ADD_NEG_MUL_2 = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg_mul''";
    T_ADD_NEG_MUL_3 = "Std.Tactic.BVDecide.Normalize.BitVec.add_neg_mul'''";
    T_ADD_SHL_EQ_OR_SHL = "BitVec.add_shiftLeft_eq_or_shiftLeft";
    T_SHL_ADD_EQ_SHL_OR = "BitVec.shiftLeft_add_eq_shiftLeft_or";
    T_USHR_SELF = "Std.Tactic.BVDecide.Normalize.BitVec.ushiftRight_self";
    T_USHR_OF_NAT_EQ = "BitVec.ushiftRight_ofNat_eq";
    T_EXTRACT_AND = "BitVec.extractLsb'_and";
    T_EXTRACT_XOR = "BitVec.extractLsb'_xor";
    T_EXTRACT_IF = "Std.Tactic.BVDecide.Normalize.BitVec.extractLsb'_if";
    T_EXTRACT_EQ_SELF = "BitVec.extractLsb'_eq_self";
    T_SHL_OF_NAT_EQ = "BitVec.shiftLeft_ofNat_eq";
    T_SSHR_Q_OF_NAT = "BitVec.sshiftRight'_ofNat_eq_sshiftRight";
    T_EQ_SELF = "eq_self";
    T_BOOL_AND_SELF = "Bool.and_self";
    T_BOOL_AND_FALSE = "Bool.and_false";
    T_BOOL_FALSE_AND = "Bool.false_and";
    T_BOOL_AND_TRUE = "Bool.and_true";
    T_BOOL_TRUE_AND = "Bool.true_and";
    T_BOOL_AND_NOT_SELF = "Bool.and_not_self";
    T_BOOL_NOT_AND_SELF = "Bool.not_and_self";
    T_BOOL_AND_SELF_LEFT = "Bool.and_self_left";
    T_BOOL_AND_SELF_RIGHT = "Bool.and_self_right";
    T_BV_BEQ_SELF = "Std.Tactic.BVDecide.Normalize.BitVec.beq_self_eq_true";
    T_ADD_LEFT_INJ = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_left_inj";
    T_ADD_LEFT_INJ_Q = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_left_inj'";
    T_ADD_RIGHT_INJ = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_right_inj";
    T_ADD_RIGHT_INJ_Q = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_right_inj'";
    T_NOT_EQ_COMM = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.not_eq_comm";
    T_NOT_EQ_COMM_Q = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.not_eq_comm'";
    T_AND_EQ_ALL_ONES = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.and_eq_allOnes";
    T_ALL_ONES_EQ_AND = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.allOnes_eq_and";
    T_ADD_CONST_BEQ_CONST = "Std.Tactic.BVDecide.Normalize.BitVec.add_const_beq_const";
    T_CONST_ADD_BEQ_CONST = "Std.Tactic.BVDecide.Normalize.BitVec.const_add_beq_const";
    T_CONST_BEQ_ADD_CONST_BEQ = "Std.Tactic.BVDecide.Normalize.BitVec.const_beq_add_const_beq";
    T_CONST_BEQ_CONST_ADD_BEQ = "Std.Tactic.BVDecide.Normalize.BitVec.const_beq_const_add_beq";
    T_ADD_LEFT_EQ_SELF = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_left_eq_self";
    T_ADD_RIGHT_EQ_SELF = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.add_right_eq_self";
    T_SELF_EQ_ADD_RIGHT = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.self_eq_add_right";
    T_SELF_EQ_ADD_LEFT = "Std.Tactic.BVDecide.Frontend.Normalize.BitVec.self_eq_add_left";
    T_BOOL_BEQ_SELF = "Std.Tactic.BVDecide.Normalize.Bool.beq_self_eq_true";
    T_BOOL_BEQ_NOT_SELF = "Bool.beq_not_self";
    T_BOOL_NOT_BEQ_SELF = "Bool.not_beq_self";
    T_BOOL_BEQ_SELF_LEFT = "Bool.beq_self_left";
    T_BOOL_BEQ_SELF_RIGHT = "Bool.beq_self_right";
    T_CAST_EQ = "BitVec.cast_eq";
    T_BOOL_OR_ELIM = "Std.Tactic.BVDecide.Normalize.Bool.or_elim";
    T_BV_OR_ELIM = "Std.Tactic.BVDecide.Normalize.BitVec.or_elim";
    T_SUB_EQ_ADD_NEG = "BitVec.sub_eq_add_neg";
    T_LT_IRREFL = "Std.Tactic.BVDecide.Normalize.BitVec.lt_irrefl";
    T_MAX_ULT_Q = "Std.Tactic.BVDecide.Normalize.BitVec.max_ult'";
    T_ULT_MAX_Q = "Std.Tactic.BVDecide.Normalize.BitVec.ult_max'";
    T_COND_SELF = "Bool.cond_self";
    T_ITE_THEN_ITE = "Std.Tactic.BVDecide.Normalize.Bool.ite_then_ite";
    T_ITE_ELSE_ITE = "Std.Tactic.BVDecide.Normalize.Bool.ite_else_ite";
    T_ITE_THEN_ITE_1 = "Std.Tactic.BVDecide.Normalize.Bool.ite_then_ite'";
    T_ITE_ELSE_ITE_1 = "Std.Tactic.BVDecide.Normalize.Bool.ite_else_ite'";
    T_ITE_THEN_ITE_2 = "Std.Tactic.BVDecide.Normalize.Bool.ite_then_ite''";
    T_ITE_ELSE_ITE_2 = "Std.Tactic.BVDecide.Normalize.Bool.ite_else_ite''";
    T_COND_POS = "Bool.cond_pos";
    T_COND_NEG = "Bool.cond_neg";
    T_EQ_TO_BEQ = "Std.Tactic.BVDecide.Normalize.Bool.eq_to_beq";
    T_AND_ONES = "Std.Tactic.BVDecide.Normalize.BitVec.and_ones";
    T_ONES_AND = "Std.Tactic.BVDecide.Normalize.BitVec.ones_and";
    T_NEG_EQ_NOT_ADD = "BitVec.neg_eq_not_add";
    T_UDIV_OF_NAT_EQ_OF_LT = "Std.Tactic.BVDecide.Normalize.BitVec.udiv_ofNat_eq_of_lt";
    T_EXTRACT_NOT_OF_LT = "BitVec.extractLsb'_not_of_lt";
    T_TWO_POW_MUL = "BitVec.twoPow_mul_eq_shiftLeft";
    T_MUL_TWO_POW = "BitVec.mul_twoPow_eq_shiftLeft";
    T_ONES_MUL = "Std.Tactic.BVDecide.Normalize.BitVec.ones_mul";
    T_MUL_ONES = "Std.Tactic.BVDecide.Normalize.BitVec.mul_ones";
    T_USHR_EQ_EXTRACT_OF_LT = "BitVec.ushiftRight_eq_extractLsb'_of_lt";
    T_USHR_EQ_ZERO = "BitVec.ushiftRight_eq_zero";
    T_SHL_EQ_CONCAT_OF_LT = "BitVec.shiftLeft_eq_concat_of_lt";
    T_SHL_EQ_ZERO = "BitVec.shiftLeft_eq_zero";
    T_EXTRACT_APPEND_EXTRACT = "BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'";
    T_NOT_EXTRACT_APPEND_NOT_EXTRACT = "BitVec.not_extractLsb'_append_not_extractLsb'_eq_not_extractLsb'";
    T_SET_WIDTH_EQ_EXTRACT = "BitVec.setWidth_eq_extractLsb'";
    T_SET_WIDTH_EQ_APPEND = "BitVec.setWidth_eq_append";
    T_SIGN_EXTEND_ELIM_Q = "Std.Tactic.BVDecide.Normalize.BitVec.signExtend_elim'";
    T_SIGN_EXTEND_ELIM = "Std.Tactic.BVDecide.Normalize.BitVec.signExtend_elim";
    T_EXTRACT_APPEND_OF_ADD_LE = "BitVec.extractLsb'_append_eq_of_add_le";
    T_EXTRACT_APPEND_OF_LE = "BitVec.extractLsb'_append_eq_of_le";
    T_EXTRACT_ADD = "BitVec.extractLsb'_add";
    T_EXTRACT_MUL = "BitVec.extractLsb'_mul";
}

// ----- expressions

fn lvls(ls: &[Level]) -> List<Level> {
    ls.iter()
        .rev()
        .fold(List::nil(), |l, u| List::cons(u.clone(), l))
}

/// `mkConst n ls`.
fn cl(n: &Name, ls: &[Level]) -> Expr {
    Expr::r#const(n.clone(), lvls(ls))
}

/// `mkConst n`.
fn c(n: &Name) -> Expr {
    cl(n, &[])
}

fn l0() -> Level {
    Level::zero()
}

fn l1() -> Level {
    Level::succ(Level::zero())
}

/// `mkAppN f args`.
fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `toExpr n` (`Nat`): `mkNatLit n`.
fn nat_e(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

/// `toExpr b` (`Bool`).
fn bool_e(b: bool) -> Expr {
    c(if b {
        N_BOOL_TRUE.get()
    } else {
        N_BOOL_FALSE.get()
    })
}

/// `toExpr (x : BitVec w)`: `BitVec.ofNat w x.toNat`, `x` given by its value.
fn bv_e(w: &Nat, v: &Nat) -> Expr {
    app(c(N_BV_OF_NAT.get()), &[&nat_e(w), &nat_e(v)])
}

/// `a == b` on expressions (`Expr.eqv`).
fn eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

/// `let_expr f a₁ … aₙ := e`.
fn le(e: &Expr, f: &Name, n: usize) -> Option<Vec<Expr>> {
    app_args(e, f, n)
}

fn small(n: u64) -> Nat {
    Nat::from_u64(n)
}

// ----- bitvector values (`BitVec w` is its `toNat` at run time)

/// `n#w`: `n % 2 ^ w`.
fn of_nat(w: &Nat, n: &Nat) -> Nat {
    bit_vec_of_nat(w, n)
}

fn as_bv(v: &Nat) -> BitVec {
    BitVec::mk(Fin::mk(v.clone()))
}

fn bv_val(x: &BitVec) -> Nat {
    x.to_fin().val().clone()
}

/// `-x` (`BitVec.neg`).
fn bv_neg(w: &Nat, v: &Nat) -> Nat {
    bv_val(&slean_init::arith::init::data::bit_vec::basic::neg(
        w,
        &as_bv(v),
    ))
}

/// `-1#w`.
fn minus_one(w: &Nat) -> Nat {
    bv_neg(w, &of_nat(w, &small(1)))
}

/// `~~~x` (`BitVec.not`).
fn bv_not(w: &Nat, v: &Nat) -> Nat {
    bv_val(&slean_init::arith::init::data::bit_vec::basic::not(
        w,
        &as_bv(v),
    ))
}

/// `k % 2 ^ w`.
fn mod_two_pow(k: &Nat, w: &Nat) -> Nat {
    k.modulo(&small(2).pow(w))
}

// ----- steps

fn cont() -> Step {
    Step::r#continue(lean_types::Option::none())
}

/// `.visit { expr, proof? := some proof }`.
fn visit(expr: Expr, proof: Expr) -> Step {
    Step::visit(mk_result(expr, Some(proof), true))
}

/// `.done { expr, proof? := some proof }`.
fn done(expr: Expr, proof: Expr) -> Step {
    Step::done(mk_result(expr, Some(proof), true))
}

fn meta<'b, 'a>(m: &'b mut SimpM<'a>) -> &'b mut MetaM<'a> {
    m.meta_m()
}

/// `getNatValue? e`.
fn nat_value(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Nat>> {
    get_nat_value_q(meta(m), e)
}

/// `getBitVecValue? e`: the width and the value.
fn bv_value(m: &mut SimpM<'_>, e: &Expr) -> R<Option<(Nat, Nat)>> {
    get_bit_vec_value_q(meta(m), e)
}

/// `mkEqRefl e`.
fn eq_refl(m: &mut SimpM<'_>, e: &Expr) -> R<Expr> {
    crate::meta::app_builder::mk_eq_refl(meta(m), e.clone())
}

/// `mkApp4 (mkConst ``BitVec.extractLsb') w start len x`.
fn extract(w: &Expr, start: &Expr, len: &Expr, x: &Expr) -> Expr {
    app(c(N_BV_EXTRACT.get()), &[w, start, len, x])
}

/// `mkApp4 (mkConst ``BitVec.cast) w w h x`.
fn cast(w: &Expr, h: &Expr, x: &Expr) -> Expr {
    app(c(N_BV_CAST.get()), &[w, w, h, x])
}

/// `mkApp (mkConst ``BitVec) w`.
fn bv_ty(w: &Expr) -> Expr {
    app(c(N_BITVEC.get()), &[w])
}

// ----- the term builders

/// `mkDecideProofWith p inst`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.mkDecideProofWith"
)]
pub fn mk_decide_proof_with(p: Expr, inst: Expr) -> Expr {
    let dec_p = app(c(N_DECIDE.get()), &[&p, &inst]);
    let bool_ty = c(N_BOOL.get());
    let dec_eq_true = app(
        cl(N_EQ.get(), &[l1()]),
        &[&bool_ty, &dec_p, &c(N_BOOL_TRUE.get())],
    );
    let h = app(
        cl(N_EQ_REFL.get(), &[l1()]),
        &[&bool_ty, &c(N_BOOL_TRUE.get())],
    );
    let h = crate::meta::app_builder::mk_expected_prop_hint(h, dec_eq_true);
    app(c(N_OF_DECIDE_EQ_TRUE.get()), &[&p, &inst, &h])
}

/// `mkApp3 (mkConst op [0]) ty (mkApp (mkConst inst) w) e`: a unary bitvector operation.
fn bv_un(e: &Expr, w: &Expr, op: &Name, inst: &Name) -> Expr {
    let ty = bv_ty(w);
    let inst = app(c(inst), &[w]);
    app(cl(op, &[l0()]), &[&ty, &inst, e])
}

/// `mkApp6 (mkConst op [0, 0, 0]) ty ty ty (mkApp2 (mkConst hinst [0]) ty (mkApp (mkConst inst) w))
/// lhs rhs`: a homogeneous binary bitvector operation.
fn bv_bin(lhs: &Expr, rhs: &Expr, w: &Expr, op: &Name, hinst: &Name, inst: &Name) -> Expr {
    let ty = bv_ty(w);
    let inst = app(cl(hinst, &[l0()]), &[&ty, &app(c(inst), &[w])]);
    app(
        cl(op, &[l0(), l0(), l0()]),
        &[&ty, &ty, &ty, &inst, lhs, rhs],
    )
}

/// `BitVec.mkComplement e wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkComplement"
)]
pub fn bv_mk_complement(e: Expr, w: Expr) -> Expr {
    bv_un(&e, &w, N_COMPLEMENT.get(), N_BV_INST_COMPLEMENT.get())
}

/// `BitVec.mkNeg e wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkNeg"
)]
pub fn bv_mk_neg(e: Expr, w: Expr) -> Expr {
    bv_un(&e, &w, N_NEG.get(), N_BV_INST_NEG.get())
}

/// `BitVec.mkOr lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkOr"
)]
pub fn bv_mk_or(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    bv_bin(
        &lhs,
        &rhs,
        &w,
        N_HOR.get(),
        N_INST_HOR.get(),
        N_BV_INST_OR.get(),
    )
}

/// `BitVec.mkAnd lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkAnd"
)]
pub fn bv_mk_and(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    bv_bin(
        &lhs,
        &rhs,
        &w,
        N_HAND.get(),
        N_INST_HAND.get(),
        N_BV_INST_AND.get(),
    )
}

/// `BitVec.mkXor lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkXor"
)]
pub fn bv_mk_xor(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    bv_bin(
        &lhs,
        &rhs,
        &w,
        N_HXOR.get(),
        N_INST_HXOR.get(),
        N_BV_INST_XOR.get(),
    )
}

/// `BitVec.mkAdd lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkAdd"
)]
pub fn bv_mk_add(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    bv_bin(
        &lhs,
        &rhs,
        &w,
        N_HADD.get(),
        N_INST_HADD.get(),
        N_BV_INST_ADD.get(),
    )
}

/// `BitVec.mkSub lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkSub"
)]
pub fn bv_mk_sub(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    bv_bin(
        &lhs,
        &rhs,
        &w,
        N_HSUB.get(),
        N_INST_HSUB.get(),
        N_BV_INST_SUB.get(),
    )
}

/// `BitVec.mkMul lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkMul"
)]
pub fn bv_mk_mul(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    bv_bin(
        &lhs,
        &rhs,
        &w,
        N_HMUL.get(),
        N_INST_HMUL.get(),
        N_BV_INST_MUL.get(),
    )
}

/// `BitVec.mkAppend lhs rhs wlExpr wrExpr wResExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkAppend"
)]
pub fn bv_mk_append(lhs: Expr, rhs: Expr, wl: Expr, wr: Expr, wres: Expr) -> Expr {
    let (lty, rty, resty) = (bv_ty(&wl), bv_ty(&wr), bv_ty(&wres));
    let inst = app(c(N_BV_INST_APPEND.get()), &[&wl, &wr]);
    app(
        cl(N_HAPPEND.get(), &[l0(), l0(), l0()]),
        &[&lty, &rty, &resty, &inst, &lhs, &rhs],
    )
}

/// `mkApp6 (mkConst op [0, 0, 0]) ty (mkConst ``Nat) ty (mkApp (mkConst inst) w) lhs rhs`.
fn bv_nat_shift(lhs: &Expr, rhs: &Expr, w: &Expr, op: &Name, inst: &Name) -> Expr {
    let ty = bv_ty(w);
    let inst = app(c(inst), &[w]);
    app(
        cl(op, &[l0(), l0(), l0()]),
        &[&ty, &c(N_NAT.get()), &ty, &inst, lhs, rhs],
    )
}

/// `BitVec.mkNatShiftRight lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkNatShiftRight"
)]
pub fn bv_mk_nat_shift_right(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    bv_nat_shift(&lhs, &rhs, &w, N_HSHR.get(), N_BV_INST_SHR_NAT.get())
}

/// `BitVec.mkNatShiftLeft lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkNatShiftLeft"
)]
pub fn bv_mk_nat_shift_left(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    bv_nat_shift(&lhs, &rhs, &w, N_HSHL.get(), N_BV_INST_SHL_NAT.get())
}

/// `BitVec.mkBEq lhs rhs wExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkBEq"
)]
pub fn bv_mk_beq(lhs: Expr, rhs: Expr, w: Expr) -> Expr {
    let ty = bv_ty(&w);
    let inst_dec = app(c(N_INST_DEC_EQ_BITVEC.get()), &[&w]);
    let inst = app(cl(N_INST_BEQ_OF_DEC_EQ.get(), &[l0()]), &[&ty, &inst_dec]);
    app(cl(N_BEQ.get(), &[l0()]), &[&ty, &inst, &lhs, &rhs])
}

/// `Bool.mkNot e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Bool.mkNot"
)]
pub fn bool_mk_not(e: Expr) -> Expr {
    app(c(N_BOOL_NOT.get()), &[&e])
}

/// `Bool.mkAnd lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Bool.mkAnd"
)]
pub fn bool_mk_and(lhs: Expr, rhs: Expr) -> Expr {
    app(c(N_BOOL_AND.get()), &[&lhs, &rhs])
}

/// `Nat.mkDecideProofEq lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkDecideProofEq"
)]
pub fn nat_mk_decide_proof_eq(lhs: Expr, rhs: Expr) -> Expr {
    let p = app(cl(N_EQ.get(), &[l1()]), &[&c(N_NAT.get()), &lhs, &rhs]);
    let inst = app(c(N_INST_DECIDABLE_EQ_NAT.get()), &[&lhs, &rhs]);
    mk_decide_proof_with(p, inst)
}

/// `p lhs rhs` for `LT.lt`/`LE.le` on `Nat`, decided by `dec lhs rhs`.
fn nat_decide_rel(lhs: &Expr, rhs: &Expr, rel: &Name, inst: &Name, dec: &Name) -> Expr {
    let p = app(cl(rel, &[l0()]), &[&c(N_NAT.get()), &c(inst), lhs, rhs]);
    let inst = app(c(dec), &[lhs, rhs]);
    mk_decide_proof_with(p, inst)
}

/// `Nat.mkDecideProofLt lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkDecideProofLt"
)]
pub fn nat_mk_decide_proof_lt(lhs: Expr, rhs: Expr) -> Expr {
    nat_decide_rel(
        &lhs,
        &rhs,
        N_LT.get(),
        N_INST_LT_NAT.get(),
        N_NAT_DEC_LT.get(),
    )
}

/// `Nat.mkDecideProofLe lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkDecideProofLe"
)]
pub fn nat_mk_decide_proof_le(lhs: Expr, rhs: Expr) -> Expr {
    nat_decide_rel(
        &lhs,
        &rhs,
        N_LE.get(),
        N_INST_LE_NAT.get(),
        N_NAT_DEC_LE.get(),
    )
}

/// `Nat.mkPow lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkPow"
)]
pub fn nat_mk_pow(lhs: Expr, rhs: Expr) -> Expr {
    let ty = c(N_NAT.get());
    let inst_pow = app(
        cl(N_INST_POW_NAT.get(), &[l0()]),
        &[&ty, &c(N_INST_NAT_POW_NAT.get())],
    );
    let inst = app(cl(N_INST_HPOW.get(), &[l0(), l0()]), &[&ty, &ty, &inst_pow]);
    app(
        cl(N_HPOW.get(), &[l0(), l0(), l0()]),
        &[&ty, &ty, &ty, &inst, &lhs, &rhs],
    )
}

/// `Nat.mkAdd lhs rhs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.mkAdd"
)]
pub fn nat_mk_add(lhs: Expr, rhs: Expr) -> Expr {
    let ty = c(N_NAT.get());
    let inst = app(
        cl(N_INST_HADD.get(), &[l0()]),
        &[&ty, &c(N_INST_ADD_NAT.get())],
    );
    app(
        cl(N_HADD.get(), &[l0(), l0(), l0()]),
        &[&ty, &ty, &ty, &inst, &lhs, &rhs],
    )
}

/// `Nat.log2Exact n`: `k` with `2 ^ k = n`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.Nat.log2Exact",
    boxed
)]
pub fn nat_log2_exact(n: &Nat) -> lean_types::Option<Nat> {
    if n.is_zero() {
        return lean_types::Option::none();
    }
    let k = slean_init::arith::init::data::nat::log2::log2(n);
    if small(2).pow(&k) == *n {
        lean_types::Option::some(k)
    } else {
        lean_types::Option::none()
    }
}

/// `isTwoPow x`: the `counter` with `1#w <<< counter = x`, none for `0#w`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.isTwoPow",
    boxed
)]
pub fn is_two_pow(w: &Nat, x: &BitVec) -> lean_types::Option<Nat> {
    if bv_val(x) == of_nat(w, &small(0)) {
        lean_types::Option::none()
    } else {
        is_two_pow_go(w, x, small(0))
    }
}

/// `isTwoPow.go x counter`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.isTwoPow.go",
    boxed
)]
pub fn is_two_pow_go(w: &Nat, x: &BitVec, counter: Nat) -> lean_types::Option<Nat> {
    let one = as_bv(&of_nat(w, &small(1)));
    let mut counter = counter;
    while counter < *w {
        let attempt = slean_init::arith::init::data::bit_vec::basic::shift_left(w, &one, &counter);
        if bv_val(&attempt) == bv_val(x) {
            return lean_types::Option::some(counter);
        }
        counter = counter.add(&small(1));
    }
    lean_types::Option::none()
}

// ----- `section SimpleUnifiers`

/// `bv_and`'s `tryIt notSide other`: `notSide` is `~~~other`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_and._redArg._lam_0",
    boxed
)]
pub fn bv_and_try_it(not_side: Expr, other: &Expr) -> bool {
    let Some(a) = le(&not_side, N_COMPLEMENT.get(), 3) else {
        return false;
    };
    eqv(&a[2], other)
}

/// `fun _ => return none`: the `MetaM (Option Simp.Step)` alternative the compiled code shares.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_add._redArg._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn return_none(_m: &mut MetaM<'_>, _u: Obj) -> R<lean_types::Option<Step>> {
    Ok(lean_types::Option::none())
}

/// `bv_and`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_and",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:140",
    keys = "c:HAnd.hAnd:6 c:BitVec:1 * c:BitVec:1 * * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_and",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_and(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HAND.get(), 6) else {
        return Ok(cont());
    };
    let (ty, lhs, rhs) = (&a[0], &a[4], &a[5]);
    let Some(t) = le(ty, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    if eqv(lhs, rhs) {
        return Ok(visit(lhs.clone(), app(c(T_AND_SELF.get()), &[w_expr, lhs])));
    }
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    if bv_and_try_it(lhs.clone(), rhs) {
        let proof = app(c(T_AND_CONTRA_Q.get()), &[w_expr, rhs]);
        Ok(visit(bv_e(&w, &of_nat(&w, &small(0))), proof))
    } else if bv_and_try_it(rhs.clone(), lhs) {
        let proof = app(c(T_AND_CONTRA.get()), &[w_expr, lhs]);
        Ok(visit(bv_e(&w, &of_nat(&w, &small(0))), proof))
    } else {
        Ok(cont())
    }
}

/// `bv_add`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_add",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:160",
    keys = "c:HAdd.hAdd:6 c:BitVec:1 * c:BitVec:1 * * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_add",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_add(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HADD.get(), 6) else {
        return Ok(cont());
    };
    let (ty, lhs, rhs) = (&a[0], &a[4], &a[5]);
    let Some(t) = le(ty, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    if eqv(lhs, rhs) {
        let expr = crate::meta::app_builder::mk_mul(
            meta(m),
            lhs.clone(),
            bv_e(&w, &of_nat(&w, &small(2))),
        )?;
        return Ok(visit(expr, app(c(T_ADD_SAME.get()), &[w_expr, lhs])));
    }
    // notAdd
    if let Some(l) = le(lhs, N_COMPLEMENT.get(), 3)
        && eqv(&l[2], rhs)
    {
        let proof = app(c(T_NOT_ADD.get()), &[w_expr, rhs]);
        return Ok(visit(bv_e(&w, &minus_one(&w)), proof));
    }
    // addNot
    if let Some(r) = le(rhs, N_COMPLEMENT.get(), 3)
        && eqv(lhs, &r[2])
    {
        let proof = app(c(T_ADD_NOT.get()), &[w_expr, lhs]);
        return Ok(visit(bv_e(&w, &minus_one(&w)), proof));
    }
    // addNeg
    if let Some(step) = bv_add_neg(m, &w, w_expr, lhs, rhs)? {
        return Ok(step);
    }
    // negAdd
    if let Some(step) = bv_neg_add(m, &w, w_expr, lhs, rhs)? {
        return Ok(step);
    }
    // addNegMul
    if let Some(step) = bv_add_neg_mul(m, w_expr, lhs, rhs)? {
        return Ok(step);
    }
    // addShiftLeft
    if let Some(r) = le(rhs, N_HSHL.get(), 6)
        && eqv(lhs, &r[5])
    {
        let expr = bv_mk_or(lhs.clone(), rhs.clone(), w_expr.clone());
        let proof = app(c(T_ADD_SHL_EQ_OR_SHL.get()), &[w_expr, lhs, &r[4]]);
        return Ok(visit(expr, proof));
    }
    // shiftLeftAdd
    if let Some(l) = le(lhs, N_HSHL.get(), 6)
        && eqv(rhs, &l[5])
    {
        let expr = bv_mk_or(lhs.clone(), rhs.clone(), w_expr.clone());
        let proof = app(c(T_SHL_ADD_EQ_SHL_OR.get()), &[w_expr, rhs, &l[4]]);
        return Ok(visit(expr, proof));
    }
    Ok(cont())
}

/// `bv_add`'s `addNeg`: `x + (~~~x + 1#w)`.
fn bv_add_neg(
    m: &mut SimpM<'_>,
    w: &Nat,
    w_expr: &Expr,
    lhs: &Expr,
    rhs: &Expr,
) -> R<Option<Step>> {
    let Some(r) = le(rhs, N_HADD.get(), 6) else {
        return Ok(None);
    };
    let (rlhs, rrhs) = (&r[4], &r[5]);
    let Some((w2, v)) = bv_value(m, rrhs)? else {
        return Ok(None);
    };
    if v != of_nat(&w2, &small(1)) {
        return Ok(None);
    }
    let Some(n) = le(rlhs, N_COMPLEMENT.get(), 3) else {
        return Ok(None);
    };
    if !eqv(&n[2], lhs) {
        return Ok(None);
    }
    let proof = app(c(T_ADD_NEG.get()), &[w_expr, lhs]);
    Ok(Some(visit(bv_e(w, &of_nat(w, &small(0))), proof)))
}

/// `bv_add`'s `negAdd`: `(~~~x + 1#w) + x`.
fn bv_neg_add(
    m: &mut SimpM<'_>,
    w: &Nat,
    w_expr: &Expr,
    lhs: &Expr,
    rhs: &Expr,
) -> R<Option<Step>> {
    let Some(l) = le(lhs, N_HADD.get(), 6) else {
        return Ok(None);
    };
    let (llhs, lrhs) = (&l[4], &l[5]);
    let Some((w2, v)) = bv_value(m, lrhs)? else {
        return Ok(None);
    };
    if v != of_nat(&w2, &small(1)) {
        return Ok(None);
    }
    let Some(n) = le(llhs, N_COMPLEMENT.get(), 3) else {
        return Ok(None);
    };
    if !eqv(&n[2], rhs) {
        return Ok(None);
    }
    let proof = app(c(T_NEG_ADD.get()), &[w_expr, rhs]);
    Ok(Some(visit(bv_e(w, &of_nat(w, &small(0))), proof)))
}

/// `bv_add`'s `addNegMul`: `~~~(x + x * y) + 1#w` and its three mirror images.
fn bv_add_neg_mul(m: &mut SimpM<'_>, w_expr: &Expr, lhs: &Expr, rhs: &Expr) -> R<Option<Step>> {
    let Some((w2, v)) = bv_value(m, rhs)? else {
        return Ok(None);
    };
    if v != of_nat(&w2, &small(1)) {
        return Ok(None);
    }
    let Some(n) = le(lhs, N_COMPLEMENT.get(), 3) else {
        return Ok(None);
    };
    let Some(s) = le(&n[2], N_HADD.get(), 6) else {
        return Ok(None);
    };
    let (llhs, lrhs) = (&s[4], &s[5]);
    if crate::data::vocab::expr::is_app_of(llhs, N_HMUL.get()) {
        let Some(mm) = le(llhs, N_HMUL.get(), 6) else {
            return Ok(None);
        };
        let (lllhs, llrhs) = (&mm[4], &mm[5]);
        if eqv(lllhs, lrhs) {
            let new_rhs = bv_mk_complement(llrhs.clone(), w_expr.clone());
            let expr = bv_mk_mul(lllhs.clone(), new_rhs, w_expr.clone());
            let proof = app(c(T_ADD_NEG_MUL_2.get()), &[w_expr, lllhs, llrhs]);
            Ok(Some(visit(expr, proof)))
        } else if eqv(llrhs, lrhs) {
            let new_lhs = bv_mk_complement(lllhs.clone(), w_expr.clone());
            let expr = bv_mk_mul(new_lhs, llrhs.clone(), w_expr.clone());
            let proof = app(c(T_ADD_NEG_MUL_3.get()), &[w_expr, llrhs, lllhs]);
            Ok(Some(visit(expr, proof)))
        } else {
            Ok(None)
        }
    } else if crate::data::vocab::expr::is_app_of(lrhs, N_HMUL.get()) {
        let Some(mm) = le(lrhs, N_HMUL.get(), 6) else {
            return Ok(None);
        };
        let (lrlhs, lrrhs) = (&mm[4], &mm[5]);
        if eqv(llhs, lrlhs) {
            let new_rhs = bv_mk_complement(lrrhs.clone(), w_expr.clone());
            let expr = bv_mk_mul(lrlhs.clone(), new_rhs, w_expr.clone());
            let proof = app(c(T_ADD_NEG_MUL.get()), &[w_expr, lrlhs, lrrhs]);
            Ok(Some(visit(expr, proof)))
        } else if eqv(llhs, lrrhs) {
            let new_lhs = bv_mk_complement(lrlhs.clone(), w_expr.clone());
            let expr = bv_mk_mul(new_lhs, lrrhs.clone(), w_expr.clone());
            let proof = app(c(T_ADD_NEG_MUL_1.get()), &[w_expr, lrrhs, lrlhs]);
            Ok(Some(visit(expr, proof)))
        } else {
            Ok(None)
        }
    } else {
        Ok(None)
    }
}

/// `shiftRight`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.shiftRight",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:257",
    keys = "c:HShiftRight.hShiftRight:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.shiftRight",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn shift_right(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HSHR.get(), 6) else {
        return Ok(cont());
    };
    let (ty, lhs, rhs) = (&a[0], &a[4], &a[5]);
    let Some(t) = le(ty, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    if eqv(lhs, rhs) {
        let proof = app(c(T_USHR_SELF.get()), &[w_expr, lhs]);
        return Ok(visit(bv_e(&w, &of_nat(&w, &small(0))), proof));
    }
    let Some(o) = le(rhs, N_BV_OF_NAT.get(), 2) else {
        return Ok(cont());
    };
    let (n_expr, k_expr) = (&o[0], &o[1]);
    let Some(n) = nat_value(m, n_expr)? else {
        return Ok(cont());
    };
    if w != n {
        return Ok(cont());
    }
    let Some(k) = nat_value(m, k_expr)? else {
        return Ok(cont());
    };
    let expr = bv_mk_nat_shift_right(lhs.clone(), nat_e(&mod_two_pow(&k, &w)), w_expr.clone());
    let proof = app(c(T_USHR_OF_NAT_EQ.get()), &[w_expr, lhs, k_expr]);
    Ok(visit(expr, proof))
}

/// `extractLsb'`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.extractLsb'",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:273",
    keys = "c:BitVec.extractLsb':4 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.extractLsb'",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn extract_lsb_q(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BV_EXTRACT.get(), 4) else {
        return Ok(cont());
    };
    let (w_expr, start_expr, len_expr, target_expr) = (&a[0], &a[1], &a[2], &a[3]);
    // `match_expr targetExpr with` as a `do` element
    let target =
        crate::meta::offset::instantiate_mvars_if_mvar_app_ref(meta(m), target_expr).into_owned();
    if let Some(t) = le(&target, N_HAND.get(), 6) {
        let (lhs, rhs) = (&t[4], &t[5]);
        let lhs2 = extract(w_expr, start_expr, len_expr, lhs);
        let rhs2 = extract(w_expr, start_expr, len_expr, rhs);
        let expr = bv_mk_and(lhs2, rhs2, len_expr.clone());
        let proof = app(
            c(T_EXTRACT_AND.get()),
            &[w_expr, lhs, rhs, start_expr, len_expr],
        );
        return Ok(visit(expr, proof));
    }
    if let Some(t) = le(&target, N_HXOR.get(), 6) {
        let (lhs, rhs) = (&t[4], &t[5]);
        let lhs2 = extract(w_expr, start_expr, len_expr, lhs);
        let rhs2 = extract(w_expr, start_expr, len_expr, rhs);
        let expr = bv_mk_xor(lhs2, rhs2, len_expr.clone());
        let proof = app(
            c(T_EXTRACT_XOR.get()),
            &[w_expr, lhs, rhs, start_expr, len_expr],
        );
        return Ok(visit(expr, proof));
    }
    if let Some(t) = le(&target, N_COND.get(), 4) {
        let (discr, then_expr, else_expr) = (&t[1], &t[2], &t[3]);
        let then2 = extract(w_expr, start_expr, len_expr, then_expr);
        let else2 = extract(w_expr, start_expr, len_expr, else_expr);
        let new_ty = bv_ty(len_expr);
        let expr = app(cl(N_COND.get(), &[l1()]), &[&new_ty, discr, &then2, &else2]);
        let proof = app(
            c(T_EXTRACT_IF.get()),
            &[w_expr, discr, then_expr, else_expr, start_expr, len_expr],
        );
        return Ok(visit(expr, proof));
    }
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    let Some(start) = nat_value(m, start_expr)? else {
        return Ok(cont());
    };
    let Some(len) = nat_value(m, len_expr)? else {
        return Ok(cont());
    };
    if !start.is_zero() || len != w {
        return Ok(cont());
    }
    let proof = app(c(T_EXTRACT_EQ_SELF.get()), &[w_expr, target_expr]);
    Ok(visit(target_expr.clone(), proof))
}

/// `shiftLeft`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.shiftLeft",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:311",
    keys = "c:HShiftLeft.hShiftLeft:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.shiftLeft",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn shift_left(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HSHL.get(), 6) else {
        return Ok(cont());
    };
    let (ty, lhs, rhs) = (&a[0], &a[4], &a[5]);
    let Some(t) = le(ty, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    let Some(o) = le(rhs, N_BV_OF_NAT.get(), 2) else {
        return Ok(cont());
    };
    let (n_expr, k_expr) = (&o[0], &o[1]);
    let Some(n) = nat_value(m, n_expr)? else {
        return Ok(cont());
    };
    if w != n {
        return Ok(cont());
    }
    let Some(k) = nat_value(m, k_expr)? else {
        return Ok(cont());
    };
    let expr = bv_mk_nat_shift_left(lhs.clone(), nat_e(&mod_two_pow(&k, &w)), w_expr.clone());
    let proof = app(c(T_SHL_OF_NAT_EQ.get()), &[w_expr, lhs, k_expr]);
    Ok(visit(expr, proof))
}

/// `sshiftRight'`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.sshiftRight'",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:323",
    keys = "c:BitVec.sshiftRight':4 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.sshiftRight'",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn sshift_right_q(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BV_SSHIFT_RIGHT_Q.get(), 4) else {
        return Ok(cont());
    };
    let (n_expr, m_expr, lhs, rhs) = (&a[0], &a[1], &a[2], &a[3]);
    let Some(n) = nat_value(m, n_expr)? else {
        return Ok(cont());
    };
    let Some(mm) = nat_value(m, m_expr)? else {
        return Ok(cont());
    };
    if n != mm {
        return Ok(cont());
    }
    let Some(o) = le(rhs, N_BV_OF_NAT.get(), 2) else {
        return Ok(cont());
    };
    let (w_expr, k_expr) = (&o[0], &o[1]);
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    if n != w {
        return Ok(cont());
    }
    let Some(k) = nat_value(m, k_expr)? else {
        return Ok(cont());
    };
    let expr = app(
        c(N_BV_SSHIFT_RIGHT.get()),
        &[w_expr, lhs, &nat_e(&mod_two_pow(&k, &w))],
    );
    let proof = app(c(T_SSHR_Q_OF_NAT.get()), &[w_expr, lhs, k_expr]);
    Ok(visit(expr, proof))
}

/// `eqSelfProc`: `x = x` is `True`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.eqSelfProc",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn eq_self_proc(_m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_EQ.get(), 3) else {
        return Ok(cont());
    };
    let (ty, lhs, rhs) = (&a[0], &a[1], &a[2]);
    if !eqv(lhs, rhs) {
        return Ok(cont());
    }
    let proof = app(cl(T_EQ_SELF.get(), &[l1()]), &[ty, lhs]);
    Ok(visit(c(N_TRUE.get()), proof))
}

/// `bv_eq_self`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_eq_self",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:342",
    keys = "c:Eq:3 c:BitVec:1 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_eq_self",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn bv_eq_self(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    eq_self_proc(m, e)
}

/// `bool_eq_self`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bool_eq_self",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:343",
    keys = "c:Eq:3 c:Bool:0 * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bool_eq_self",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn bool_eq_self(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    eq_self_proc(m, e)
}

/// `bool_and`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bool_and",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:345",
    keys = "c:Bool.and:2 * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bool_and",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bool_and(_m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BOOL_AND.get(), 2) else {
        return Ok(cont());
    };
    let (lhs, rhs) = (&a[0], &a[1]);
    if eqv(lhs, rhs) {
        return Ok(visit(lhs.clone(), app(c(T_BOOL_AND_SELF.get()), &[lhs])));
    }
    let is_const = |e: &Expr, n: &Name| le(e, n, 0).is_some();
    // falseAnd, andFalse, andTrue, trueAnd
    if is_const(lhs, N_BOOL_FALSE.get()) {
        let proof = app(c(T_BOOL_FALSE_AND.get()), &[rhs]);
        return Ok(visit(c(N_BOOL_FALSE.get()), proof));
    }
    if is_const(rhs, N_BOOL_FALSE.get()) {
        let proof = app(c(T_BOOL_AND_FALSE.get()), &[lhs]);
        return Ok(visit(c(N_BOOL_FALSE.get()), proof));
    }
    if is_const(rhs, N_BOOL_TRUE.get()) {
        return Ok(visit(lhs.clone(), app(c(T_BOOL_AND_TRUE.get()), &[lhs])));
    }
    if is_const(lhs, N_BOOL_TRUE.get()) {
        return Ok(visit(rhs.clone(), app(c(T_BOOL_TRUE_AND.get()), &[rhs])));
    }
    // andNotSelf, notAndSelf
    if let Some(r) = le(rhs, N_BOOL_NOT.get(), 1)
        && eqv(lhs, &r[0])
    {
        let proof = app(c(T_BOOL_AND_NOT_SELF.get()), &[lhs]);
        return Ok(visit(bool_e(false), proof));
    }
    if let Some(l) = le(lhs, N_BOOL_NOT.get(), 1)
        && eqv(&l[0], rhs)
    {
        let proof = app(c(T_BOOL_NOT_AND_SELF.get()), &[&l[0]]);
        return Ok(visit(bool_e(false), proof));
    }
    // andSelfLeft, andSelfRight
    if let Some(r) = le(rhs, N_BOOL_AND.get(), 2)
        && eqv(lhs, &r[0])
    {
        let expr = app(c(N_BOOL_AND.get()), &[lhs, &r[1]]);
        let proof = app(c(T_BOOL_AND_SELF_LEFT.get()), &[lhs, &r[1]]);
        return Ok(visit(expr, proof));
    }
    if let Some(l) = le(lhs, N_BOOL_AND.get(), 2)
        && eqv(rhs, &l[1])
    {
        let expr = app(c(N_BOOL_AND.get()), &[&l[0], rhs]);
        let proof = app(c(T_BOOL_AND_SELF_RIGHT.get()), &[&l[0], rhs]);
        return Ok(visit(expr, proof));
    }
    Ok(cont())
}

/// `bv_beq`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_beq",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:406",
    keys = "c:BEq.beq:4 c:BitVec:1 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_beq",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_beq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BEQ.get(), 4) else {
        return Ok(cont());
    };
    let (ty, lhs, rhs) = (&a[0], &a[2], &a[3]);
    let Some(t) = le(ty, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    if eqv(lhs, rhs) {
        let proof = app(c(T_BV_BEQ_SELF.get()), &[w_expr, lhs]);
        return Ok(visit(bool_e(true), proof));
    }
    let beq = |l: &Expr, r: &Expr, w: &Expr| bv_mk_beq(l.clone(), r.clone(), w.clone());
    // addInj
    if let (Some(l), Some(r)) = (le(lhs, N_HADD.get(), 6), le(rhs, N_HADD.get(), 6)) {
        let (llhs, lrhs, rlhs, rrhs) = (&l[4], &l[5], &r[4], &r[5]);
        let found = if eqv(lrhs, rrhs) {
            Some((
                beq(llhs, rlhs, w_expr),
                T_ADD_LEFT_INJ.get(),
                [llhs, rlhs, lrhs],
            ))
        } else if eqv(lrhs, rlhs) {
            Some((
                beq(llhs, rrhs, w_expr),
                T_ADD_LEFT_INJ_Q.get(),
                [llhs, rrhs, lrhs],
            ))
        } else if eqv(llhs, rlhs) {
            Some((
                beq(lrhs, rrhs, w_expr),
                T_ADD_RIGHT_INJ.get(),
                [lrhs, rrhs, llhs],
            ))
        } else if eqv(llhs, rrhs) {
            Some((
                beq(lrhs, rlhs, w_expr),
                T_ADD_RIGHT_INJ_Q.get(),
                [lrhs, rlhs, llhs],
            ))
        } else {
            None
        };
        if let Some((expr, thm, [x, y, z])) = found {
            return Ok(visit(expr, app(c(thm), &[w_expr, x, y, z])));
        }
    }
    // notEqComm
    if let Some((w2, rhs_val)) = bv_value(m, rhs)?
        && let Some(l) = le(lhs, N_COMPLEMENT.get(), 3)
    {
        let inner_lhs = &l[2];
        let expr = beq(inner_lhs, &bv_e(&w2, &bv_not(&w2, &rhs_val)), &nat_e(&w2));
        let proof = app(c(T_NOT_EQ_COMM.get()), &[&nat_e(&w2), inner_lhs, rhs]);
        return Ok(visit(expr, proof));
    }
    // notEqComm'
    if let Some((w2, lhs_val)) = bv_value(m, lhs)?
        && let Some(r) = le(rhs, N_COMPLEMENT.get(), 3)
    {
        let inner_rhs = &r[2];
        let expr = beq(inner_rhs, &bv_e(&w2, &bv_not(&w2, &lhs_val)), &nat_e(&w2));
        let proof = app(c(T_NOT_EQ_COMM_Q.get()), &[&nat_e(&w2), lhs, inner_rhs]);
        return Ok(visit(expr, proof));
    }
    // andEqAllOnes
    if let Some((w2, rhs_val)) = bv_value(m, rhs)?
        && minus_one(&w2) == rhs_val
        && let Some(l) = le(lhs, N_HAND.get(), 6)
    {
        let (llhs, lrhs) = (&l[4], &l[5]);
        let we = nat_e(&w2);
        let expr = app(
            c(N_BOOL_AND.get()),
            &[&beq(llhs, rhs, &we), &beq(lrhs, rhs, &we)],
        );
        let proof = app(c(T_AND_EQ_ALL_ONES.get()), &[&we, llhs, lrhs]);
        return Ok(visit(expr, proof));
    }
    // allOnesEqAnd
    if let Some((w2, lhs_val)) = bv_value(m, lhs)?
        && minus_one(&w2) == lhs_val
        && let Some(r) = le(rhs, N_HAND.get(), 6)
    {
        let (rlhs, rrhs) = (&r[4], &r[5]);
        let we = nat_e(&w2);
        let expr = app(
            c(N_BOOL_AND.get()),
            &[&beq(rlhs, lhs, &we), &beq(rrhs, lhs, &we)],
        );
        let proof = app(c(T_ALL_ONES_EQ_AND.get()), &[&we, rlhs, rrhs]);
        return Ok(visit(expr, proof));
    }
    // addConstBeqConst, constAddBeqConst
    if let Some(l) = le(lhs, N_HADD.get(), 6) {
        let (llhs, lrhs) = (&l[4], &l[5]);
        if let Some((_, lrhs_val)) = bv_value(m, lrhs)?
            && let Some((w2, rhs_val)) = bv_value(m, rhs)?
        {
            let we = nat_e(&w2);
            let expr = beq(llhs, &bv_mk_sub(rhs.clone(), lrhs.clone(), we.clone()), &we);
            let proof = app(
                c(T_ADD_CONST_BEQ_CONST.get()),
                &[&we, &nat_e(&lrhs_val), &nat_e(&rhs_val), llhs],
            );
            return Ok(visit(expr, proof));
        }
        if let Some((_, llhs_val)) = bv_value(m, llhs)?
            && let Some((w2, rhs_val)) = bv_value(m, rhs)?
        {
            let we = nat_e(&w2);
            let expr = beq(lrhs, &bv_mk_sub(rhs.clone(), llhs.clone(), we.clone()), &we);
            let proof = app(
                c(T_CONST_ADD_BEQ_CONST.get()),
                &[&we, &nat_e(&llhs_val), lrhs, &nat_e(&rhs_val)],
            );
            return Ok(visit(expr, proof));
        }
    }
    // constBeqAddConstBeq, constBeqConstAddBeq
    if let Some(r) = le(rhs, N_HADD.get(), 6) {
        let (rlhs, rrhs) = (&r[4], &r[5]);
        if let Some((_, rrhs_val)) = bv_value(m, rrhs)?
            && let Some((w2, lhs_val)) = bv_value(m, lhs)?
        {
            let we = nat_e(&w2);
            let expr = beq(rlhs, &bv_mk_sub(lhs.clone(), rrhs.clone(), we.clone()), &we);
            let proof = app(
                c(T_CONST_BEQ_ADD_CONST_BEQ.get()),
                &[&we, &nat_e(&lhs_val), rlhs, &nat_e(&rrhs_val)],
            );
            return Ok(visit(expr, proof));
        }
        if let Some((_, rlhs_val)) = bv_value(m, rlhs)?
            && let Some((w2, lhs_val)) = bv_value(m, lhs)?
        {
            let we = nat_e(&w2);
            let expr = beq(rrhs, &bv_mk_sub(lhs.clone(), rlhs.clone(), we.clone()), &we);
            let proof = app(
                c(T_CONST_BEQ_CONST_ADD_BEQ.get()),
                &[&we, &nat_e(&lhs_val), &nat_e(&rlhs_val), rrhs],
            );
            return Ok(visit(expr, proof));
        }
    }
    let zero = bv_e(&w, &of_nat(&w, &small(0)));
    // addLeftEqSelf, addRightEqSelf
    if let Some(l) = le(lhs, N_HADD.get(), 6) {
        let (llhs, lrhs) = (&l[4], &l[5]);
        if eqv(lrhs, rhs) {
            let proof = app(c(T_ADD_LEFT_EQ_SELF.get()), &[&nat_e(&w), llhs, lrhs]);
            return Ok(visit(beq(llhs, &zero, w_expr), proof));
        }
        if eqv(llhs, rhs) {
            let proof = app(c(T_ADD_RIGHT_EQ_SELF.get()), &[&nat_e(&w), llhs, lrhs]);
            return Ok(visit(beq(lrhs, &zero, w_expr), proof));
        }
    }
    // selfEqAddRight, selfEqAddLeft
    if let Some(r) = le(rhs, N_HADD.get(), 6) {
        let (rlhs, rrhs) = (&r[4], &r[5]);
        if eqv(rlhs, lhs) {
            let proof = app(c(T_SELF_EQ_ADD_RIGHT.get()), &[&nat_e(&w), rlhs, rrhs]);
            return Ok(visit(beq(rrhs, &zero, w_expr), proof));
        }
        if eqv(rrhs, lhs) {
            let proof = app(c(T_SELF_EQ_ADD_LEFT.get()), &[&nat_e(&w), rrhs, rlhs]);
            return Ok(visit(beq(rlhs, &zero, w_expr), proof));
        }
    }
    Ok(cont())
}

/// `bool_beq`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bool_beq",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:625",
    keys = "c:BEq.beq:4 c:Bool:0 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bool_beq",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bool_beq(_m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BEQ.get(), 4) else {
        return Ok(cont());
    };
    let (lhs, rhs) = (&a[2], &a[3]);
    if eqv(lhs, rhs) {
        let proof = app(c(T_BOOL_BEQ_SELF.get()), &[lhs]);
        return Ok(visit(bool_e(true), proof));
    }
    // notSelf, selfNot
    if let Some(r) = le(rhs, N_BOOL_NOT.get(), 1)
        && eqv(lhs, &r[0])
    {
        return Ok(visit(
            bool_e(false),
            app(c(T_BOOL_BEQ_NOT_SELF.get()), &[lhs]),
        ));
    }
    if let Some(l) = le(lhs, N_BOOL_NOT.get(), 1)
        && eqv(&l[0], rhs)
    {
        return Ok(visit(
            bool_e(false),
            app(c(T_BOOL_NOT_BEQ_SELF.get()), &[&l[0]]),
        ));
    }
    // selfLeft, selfRight
    if let Some(r) = le(rhs, N_BEQ.get(), 4)
        && eqv(lhs, &r[2])
    {
        let proof = app(c(T_BOOL_BEQ_SELF_LEFT.get()), &[lhs, &r[3]]);
        return Ok(visit(r[3].clone(), proof));
    }
    if let Some(l) = le(lhs, N_BEQ.get(), 4)
        && eqv(rhs, &l[3])
    {
        let proof = app(c(T_BOOL_BEQ_SELF_RIGHT.get()), &[&l[2], rhs]);
        return Ok(visit(l[2].clone(), proof));
    }
    Ok(cont())
}

/// `cast`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.cast",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:661",
    keys = "c:BitVec.cast:4 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.cast",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_cast(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BV_CAST.get(), 4) else {
        return Ok(cont());
    };
    let (n_expr, m_expr, h_expr, target_expr) = (&a[0], &a[1], &a[2], &a[3]);
    let Some(n) = nat_value(m, n_expr)? else {
        return Ok(cont());
    };
    let Some(mm) = nat_value(m, m_expr)? else {
        return Ok(cont());
    };
    if n != mm {
        return Ok(cont());
    }
    let proof = app(c(T_CAST_EQ.get()), &[n_expr, h_expr, target_expr]);
    Ok(visit(target_expr.clone(), proof))
}

/// `bool_or_elim`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bool_or_elim",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:669",
    keys = "c:Bool.or:2 * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bool_or_elim",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn bool_or_elim(_m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BOOL_OR.get(), 2) else {
        return Ok(cont());
    };
    let (lhs, rhs) = (&a[0], &a[1]);
    let new_lhs = app(c(N_BOOL_NOT.get()), &[lhs]);
    let new_rhs = app(c(N_BOOL_NOT.get()), &[rhs]);
    let expr = app(
        c(N_BOOL_NOT.get()),
        &[&app(c(N_BOOL_AND.get()), &[&new_lhs, &new_rhs])],
    );
    let proof = app(c(T_BOOL_OR_ELIM.get()), &[lhs, rhs]);
    Ok(visit(expr, proof))
}

/// `bv_or_elim`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_or_elim",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:677",
    keys = "c:HOr.hOr:6 c:BitVec:1 * c:BitVec:1 * * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_or_elim",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn bv_or_elim(_m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HOR.get(), 6) else {
        return Ok(cont());
    };
    let (ty, lhs, rhs) = (&a[0], &a[4], &a[5]);
    let Some(t) = le(ty, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    let new_lhs = bv_mk_complement(lhs.clone(), w_expr.clone());
    let new_rhs = bv_mk_complement(rhs.clone(), w_expr.clone());
    let expr = bv_mk_complement(bv_mk_and(new_lhs, new_rhs, w_expr.clone()), w_expr.clone());
    let proof = app(c(T_BV_OR_ELIM.get()), &[w_expr, lhs, rhs]);
    Ok(visit(expr, proof))
}

/// `bv_sub_elim`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_sub_elim",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:686",
    keys = "c:HSub.hSub:6 c:BitVec:1 * c:BitVec:1 * * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_sub_elim",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn bv_sub_elim(_m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HSUB.get(), 6) else {
        return Ok(cont());
    };
    let (ty, lhs, rhs) = (&a[0], &a[4], &a[5]);
    let Some(t) = le(ty, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    let new_rhs = bv_mk_neg(rhs.clone(), w_expr.clone());
    let expr = bv_mk_add(lhs.clone(), new_rhs, w_expr.clone());
    let proof = app(c(T_SUB_EQ_ADD_NEG.get()), &[w_expr, lhs, rhs]);
    Ok(visit(expr, proof))
}

/// `ult`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.ult",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:694",
    keys = "c:BitVec.ult:3 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.ult",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn ult(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BV_ULT.get(), 3) else {
        return Ok(cont());
    };
    let (w_expr, lhs, rhs) = (&a[0], &a[1], &a[2]);
    if eqv(lhs, rhs) {
        let proof = app(c(T_LT_IRREFL.get()), &[w_expr, lhs]);
        return Ok(done(c(N_BOOL_FALSE.get()), proof));
    }
    // maxUlt
    if let Some((w, lhs_value)) = bv_value(m, lhs)?
        && lhs_value == minus_one(&w)
    {
        let proof = app(c(T_MAX_ULT_Q.get()), &[&nat_e(&w), rhs]);
        return Ok(visit(bool_e(false), proof));
    }
    // lt_allOnes
    if let Some((w, rhs_value)) = bv_value(m, rhs)?
        && rhs_value == minus_one(&w)
    {
        let all_ones = bv_e(&w, &minus_one(&w));
        let expr = app(
            c(N_BOOL_NOT.get()),
            &[&bv_mk_beq(lhs.clone(), all_ones, w_expr.clone())],
        );
        let proof = app(c(T_ULT_MAX_Q.get()), &[w_expr, lhs]);
        return Ok(visit(expr, proof));
    }
    Ok(cont())
}

/// `cond_simplify`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.cond_simplify",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:719",
    keys = "c:cond:4 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.cond_simplify",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn cond_simplify(_m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_COND.get(), 4) else {
        return Ok(cont());
    };
    let (alpha, cnd, then_expr, else_expr) = (&a[0], &a[1], &a[2], &a[3]);
    let levels =
        crate::data::vocab::expr::const_levels_bang(&crate::data::vocab::expr::get_app_fn(&e));
    let ls: Vec<Level> = levels.iter().cloned().collect();
    let [lvl] = ls.as_slice() else {
        return Ok(cont());
    };
    let lv = std::slice::from_ref(lvl);
    if eqv(then_expr, else_expr) {
        let proof = app(cl(T_COND_SELF.get(), lv), &[alpha, cnd, then_expr]);
        return Ok(visit(then_expr.clone(), proof));
    }
    let cond = |c2: &Expr, t: &Expr, f: &Expr| app(cl(N_COND.get(), lv), &[alpha, c2, t, f]);
    let thm = |n: &Name, args: [&Expr; 5]| app(cl(n, lv), &args);
    let then_cond = le(then_expr, N_COND.get(), 4);
    let else_cond = le(else_expr, N_COND.get(), 4);
    // iteThenIte, iteElseIte
    if let Some(t) = &then_cond
        && eqv(cnd, &t[1])
    {
        let proof = thm(T_ITE_THEN_ITE.get(), [alpha, cnd, &t[2], &t[3], else_expr]);
        return Ok(visit(cond(cnd, &t[2], else_expr), proof));
    }
    if let Some(f) = &else_cond
        && eqv(cnd, &f[1])
    {
        let proof = thm(T_ITE_ELSE_ITE.get(), [alpha, cnd, then_expr, &f[2], &f[3]]);
        return Ok(visit(cond(cnd, then_expr, &f[3]), proof));
    }
    // iteThenIte', iteElseIte'
    if let Some(t) = &then_cond
        && eqv(&t[2], else_expr)
    {
        let c2 = &t[1];
        let new_c = bool_mk_and(cnd.clone(), bool_mk_not(c2.clone()));
        let proof = thm(T_ITE_THEN_ITE_1.get(), [alpha, cnd, c2, &t[2], &t[3]]);
        return Ok(visit(cond(&new_c, &t[3], else_expr), proof));
    }
    if let Some(f) = &else_cond
        && eqv(then_expr, &f[2])
    {
        let c2 = &f[1];
        let new_c = bool_mk_and(bool_mk_not(cnd.clone()), bool_mk_not(c2.clone()));
        let proof = thm(T_ITE_ELSE_ITE_1.get(), [alpha, cnd, c2, then_expr, &f[3]]);
        return Ok(visit(cond(&new_c, &f[3], then_expr), proof));
    }
    // iteThenIte'', iteElseIte''
    if let Some(t) = &then_cond
        && eqv(&t[3], else_expr)
    {
        let c2 = &t[1];
        let new_c = bool_mk_and(cnd.clone(), c2.clone());
        let proof = thm(T_ITE_THEN_ITE_2.get(), [alpha, cnd, c2, &t[3], &t[2]]);
        return Ok(visit(cond(&new_c, &t[2], else_expr), proof));
    }
    if let Some(f) = &else_cond
        && eqv(then_expr, &f[3])
    {
        let c2 = &f[1];
        let new_c = bool_mk_and(bool_mk_not(cnd.clone()), c2.clone());
        let proof = thm(T_ITE_ELSE_ITE_2.get(), [alpha, cnd, c2, then_expr, &f[2]]);
        return Ok(visit(cond(&new_c, &f[2], then_expr), proof));
    }
    Ok(cont())
}

// ----- the rest (after `end SimpleUnifiers`)

/// `reduceCond` (`↓`): `cond c tb eb` with `c` simplified to `true` or `false`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.reduceCond",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:824",
    keys = "c:cond:4 * * * *",
    sets = "bv_normalize",
    pre
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.reduceCond",
    monad = MetaSimpM,
    boxed
)]
pub fn reduce_cond(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_COND.get(), 4) else {
        return Ok(cont());
    };
    // `f@cond`: the head as the match reached it (each function cleaned up on the way)
    let mut f = crate::data::vocab::expr2::cleanup_annotations(&e);
    for _ in 0..4 {
        f = crate::data::vocab::expr2::cleanup_annotations(crate::data::vocab::expr::app_fn_bang(
            &f,
        ));
    }
    let (alpha, cnd, tb, eb) = (&a[0], &a[1], &a[2], &a[3]);
    let r = crate::simp::types::simp(m, cnd.clone())?;
    let head = crate::data::vocab::expr2::cleanup_annotations(r.expr());
    for (lit, thm, branch) in [
        (N_BOOL_TRUE.get(), T_COND_POS.get(), tb),
        (N_BOOL_FALSE.get(), T_COND_NEG.get(), eb),
    ] {
        if crate::data::vocab::expr::is_const_of(&head, lit) {
            let ls: Vec<Level> = crate::data::vocab::expr::const_levels_bang(&f)
                .iter()
                .cloned()
                .collect();
            let thm = app(cl(thm, &ls), &[alpha, cnd, tb, eb]);
            let p = crate::simp::types::result_get_proof(meta(m), &r)?;
            return Ok(visit(branch.clone(), Expr::app(thm, p)));
        }
    }
    Ok(cont())
}

/// `eqToBEq`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.eqToBEq",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:836",
    keys = "c:Eq:3 c:Bool:0 * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.eqToBEq",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn eq_to_beq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_EQ.get(), 3) else {
        return Ok(cont());
    };
    let (lhs, rhs) = (&a[1], &a[2]);
    // `match_expr rhs with | Bool.true => …` as a `do` element
    let r = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(meta(m), rhs).into_owned();
    if le(&r, N_BOOL_TRUE.get(), 0).is_some() {
        return Ok(cont());
    }
    let beq_app =
        crate::meta::app_builder::mk_app_m(meta(m), N_BEQ.get(), &[lhs.clone(), rhs.clone()])?;
    let new = app(
        cl(N_EQ.get(), &[l1()]),
        &[&c(N_BOOL.get()), &beq_app, &c(N_BOOL_TRUE.get())],
    );
    let proof = app(c(T_EQ_TO_BEQ.get()), &[lhs, rhs]);
    Ok(done(new, proof))
}

/// `andOnes`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.andOnes",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:846",
    keys = "c:HAnd.hAnd:6 c:BitVec:1 * c:BitVec:1 * * * * c:BitVec.ofNat:2 * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.andOnes",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn and_ones(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HAND.get(), 6) else {
        return Ok(cont());
    };
    let (lhs, rhs) = (&a[4], &a[5]);
    let Some((w, rhs_value)) = bv_value(m, rhs)? else {
        return Ok(cont());
    };
    if rhs_value != minus_one(&w) {
        return Ok(cont());
    }
    let proof = app(c(T_AND_ONES.get()), &[&nat_e(&w), lhs]);
    Ok(visit(lhs.clone(), proof))
}

/// `onesAnd`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.onesAnd",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:855",
    keys = "c:HAnd.hAnd:6 c:BitVec:1 * c:BitVec:1 * * * c:BitVec.ofNat:2 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.onesAnd",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn ones_and(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HAND.get(), 6) else {
        return Ok(cont());
    };
    let (lhs, rhs) = (&a[4], &a[5]);
    let Some((w, lhs_value)) = bv_value(m, lhs)? else {
        return Ok(cont());
    };
    if lhs_value != minus_one(&w) {
        return Ok(cont());
    }
    let proof = app(c(T_ONES_AND.get()), &[&nat_e(&w), rhs]);
    Ok(visit(rhs.clone(), proof))
}

/// `neg_eq_not_add`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.neg_eq_not_add",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:865",
    keys = "c:Neg.neg:3 c:BitVec:1 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.neg_eq_not_add",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn neg_eq_not_add(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_NEG.get(), 3) else {
        return Ok(cont());
    };
    let (typ, val) = (&a[0], &a[2]);
    let Some(t) = le(typ, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    if bv_value(m, val)?.is_some() {
        return Ok(cont());
    }
    let proof = app(c(T_NEG_EQ_NOT_ADD.get()), &[&nat_e(&w), val]);
    let expr = bv_mk_add(
        bv_mk_complement(val.clone(), w_expr.clone()),
        bv_e(&w, &of_nat(&w, &small(1))),
        w_expr.clone(),
    );
    Ok(visit(expr, proof))
}

/// `bv_udiv_of_two_pow`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_udiv_of_two_pow",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:883",
    keys = "c:HDiv.hDiv:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * c:BitVec.ofNat:2 * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_udiv_of_two_pow",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_udiv_of_two_pow(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HDIV.get(), 6) else {
        return Ok(cont());
    };
    let (x, y) = (&a[4], &a[5]);
    let Some((w, y_val)) = bv_value(m, y)? else {
        return Ok(cont());
    };
    let n = y_val;
    let Some(k) = nat_log2_exact(&n).get().cloned() else {
        return Ok(cont());
    };
    if k >= w {
        return Ok(cont());
    }
    let rhs = bv_mk_nat_shift_right(x.clone(), nat_e(&k), nat_e(&w));
    let hk = nat_mk_decide_proof_eq(nat_mk_pow(nat_e(&small(2)), nat_e(&k)), nat_e(&n));
    let hlt = nat_mk_decide_proof_lt(nat_e(&k), nat_e(&w));
    let proof = app(
        c(T_UDIV_OF_NAT_EQ_OF_LT.get()),
        &[&nat_e(&w), x, &nat_e(&n), &nat_e(&k), &hk, &hlt],
    );
    Ok(done(rhs, proof))
}

/// `bv_extractLsb'_not`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_extractLsb'_not",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:903",
    keys = "c:BitVec.extractLsb':4 * * * c:Complement.complement:3 c:BitVec:1 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_extractLsb'_not",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_extract_lsb_q_not(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BV_EXTRACT.get(), 4) else {
        return Ok(cont());
    };
    let (initial_width, start, len, inner) = (&a[0], &a[1], &a[2], &a[3]);
    let Some(initial_width_val) = nat_value(m, initial_width)? else {
        return Ok(cont());
    };
    let Some(start_val) = nat_value(m, start)? else {
        return Ok(cont());
    };
    let Some(len_val) = nat_value(m, len)? else {
        return Ok(cont());
    };
    if start_val.add(&len_val) >= initial_width_val {
        return Ok(cont());
    }
    let Some(n) = le(inner, N_COMPLEMENT.get(), 3) else {
        return Ok(cont());
    };
    let inner = &n[2];
    let new_inner = extract(initial_width, start, len, inner);
    let expr = bv_mk_complement(new_inner, len.clone());
    let lt = nat_mk_decide_proof_lt(
        nat_mk_add(start.clone(), len.clone()),
        initial_width.clone(),
    );
    let proof = app(
        c(T_EXTRACT_NOT_OF_LT.get()),
        &[initial_width, inner, start, len, &lt],
    );
    Ok(visit(expr, proof))
}

/// `bv_twoPow_mul`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_twoPow_mul",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:932",
    keys = "c:HMul.hMul:6 c:BitVec:1 * c:BitVec:1 * * * c:BitVec.ofNat:2 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_twoPow_mul",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_two_pow_mul(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HMUL.get(), 6) else {
        return Ok(cont());
    };
    let (lhs_expr, rhs) = (&a[4], &a[5]);
    let Some((w, lhs)) = bv_value(m, lhs_expr)? else {
        return Ok(cont());
    };
    let Some(pow) = is_two_pow(&w, &as_bv(&lhs)).get().cloned() else {
        return Ok(cont());
    };
    let expr = bv_mk_nat_shift_left(rhs.clone(), nat_e(&pow), nat_e(&w));
    let proof = app(c(T_TWO_POW_MUL.get()), &[&nat_e(&w), rhs, &nat_e(&pow)]);
    Ok(visit(expr, proof))
}

/// `bv_mul_twoPow`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_mul_twoPow",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:940",
    keys = "c:HMul.hMul:6 c:BitVec:1 * c:BitVec:1 * * * * c:BitVec.ofNat:2 * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_mul_twoPow",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_mul_two_pow(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HMUL.get(), 6) else {
        return Ok(cont());
    };
    let (lhs, rhs_expr) = (&a[4], &a[5]);
    let Some((w, rhs)) = bv_value(m, rhs_expr)? else {
        return Ok(cont());
    };
    let Some(pow) = is_two_pow(&w, &as_bv(&rhs)).get().cloned() else {
        return Ok(cont());
    };
    let expr = bv_mk_nat_shift_left(lhs.clone(), nat_e(&pow), nat_e(&w));
    let proof = app(c(T_MUL_TWO_POW.get()), &[&nat_e(&w), lhs, &nat_e(&pow)]);
    Ok(visit(expr, proof))
}

/// `bv_ones_mul`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_ones_mul",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:948",
    keys = "c:HMul.hMul:6 c:BitVec:1 * c:BitVec:1 * * * c:BitVec.ofNat:2 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_ones_mul",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_ones_mul(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HMUL.get(), 6) else {
        return Ok(cont());
    };
    let (lhs_expr, rhs) = (&a[4], &a[5]);
    let Some((w, lhs)) = bv_value(m, lhs_expr)? else {
        return Ok(cont());
    };
    if minus_one(&w) != lhs {
        return Ok(cont());
    }
    let expr = bv_mk_neg(rhs.clone(), nat_e(&w));
    let proof = app(c(T_ONES_MUL.get()), &[&nat_e(&w), rhs]);
    Ok(visit(expr, proof))
}

/// `bv_mul_ones`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_mul_ones",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:956",
    keys = "c:HMul.hMul:6 c:BitVec:1 * c:BitVec:1 * * * * c:BitVec.ofNat:2 * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_mul_ones",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_mul_ones(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_HMUL.get(), 6) else {
        return Ok(cont());
    };
    let (lhs, rhs_expr) = (&a[4], &a[5]);
    let Some((w, rhs)) = bv_value(m, rhs_expr)? else {
        return Ok(cont());
    };
    if minus_one(&w) != rhs {
        return Ok(cont());
    }
    let expr = bv_mk_neg(lhs.clone(), nat_e(&w));
    let proof = app(c(T_MUL_ONES.get()), &[&nat_e(&w), lhs]);
    Ok(visit(expr, proof))
}

/// `bv_elim_ushiftRight_const` and `bv_elim_shiftLeft_const`: a shift by a constant as an
/// extraction appended to zeros (`left`: the zeros go on the right), or zero.
fn elim_shift_const(m: &mut SimpM<'_>, e: &Expr, left: bool) -> R<Step> {
    let op = if left { N_HSHL.get() } else { N_HSHR.get() };
    let Some(a) = le(e, op, 6) else {
        return Ok(cont());
    };
    let (bv_type, lhs_expr, rhs_expr) = (&a[0], &a[4], &a[5]);
    let Some(rhs) = nat_value(m, rhs_expr)? else {
        return Ok(cont());
    };
    let Some(t) = le(bv_type, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let w_expr = &t[0];
    let Some(w) = nat_value(m, w_expr)? else {
        return Ok(cont());
    };
    if rhs < w {
        let zero = bv_e(&rhs, &of_nat(&rhs, &small(0)));
        let new_len = w.sub(&rhs);
        let new_len_expr = nat_e(&new_len);
        let total = nat_e(&new_len.add(&rhs));
        let concat = if left {
            let extract = extract(w_expr, &nat_e(&small(0)), &new_len_expr, lhs_expr);
            bv_mk_append(extract, zero, new_len_expr, nat_e(&rhs), total)
        } else {
            let extract = extract(w_expr, rhs_expr, &new_len_expr, lhs_expr);
            bv_mk_append(zero, extract, nat_e(&rhs), new_len_expr, total)
        };
        let expr = cast(w_expr, &eq_refl(m, w_expr)?, &concat);
        let h = nat_mk_decide_proof_lt(rhs_expr.clone(), w_expr.clone());
        let thm = if left {
            T_SHL_EQ_CONCAT_OF_LT.get()
        } else {
            T_USHR_EQ_EXTRACT_OF_LT.get()
        };
        Ok(done(expr, app(c(thm), &[w_expr, lhs_expr, rhs_expr, &h])))
    } else {
        let expr = bv_e(&w, &of_nat(&w, &small(0)));
        let h = nat_mk_decide_proof_le(w_expr.clone(), rhs_expr.clone());
        let thm = if left {
            T_SHL_EQ_ZERO.get()
        } else {
            T_USHR_EQ_ZERO.get()
        };
        Ok(done(expr, app(c(thm), &[w_expr, lhs_expr, rhs_expr, &h])))
    }
}

/// `bv_elim_ushiftRight_const`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_elim_ushiftRight_const",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:964",
    keys = "c:HShiftRight.hShiftRight:6 c:BitVec:1 * c:Nat:0 c:BitVec:1 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_elim_ushiftRight_const",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_elim_ushift_right_const(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    elim_shift_const(m, &e, false)
}

/// `bv_elim_shiftLeft_const`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_elim_shiftLeft_const",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:985",
    keys = "c:HShiftLeft.hShiftLeft:6 c:BitVec:1 * c:Nat:0 c:BitVec:1 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_elim_shiftLeft_const",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_elim_shift_left_const(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    elim_shift_const(m, &e, true)
}

/// `bv_concat_extract` and `bv_concat_not_extract` (`not`: both sides complemented): adjacent
/// extractions of one value appended as one extraction.
fn concat_extract(m: &mut SimpM<'_>, e: &Expr, not: bool) -> R<Step> {
    let Some(a) = le(e, N_HAPPEND.get(), 6) else {
        return Ok(cont());
    };
    let (mut lhs_expr, mut rhs_expr) = (a[4].clone(), a[5].clone());
    if not {
        let Some(l) = le(&lhs_expr, N_COMPLEMENT.get(), 3) else {
            return Ok(cont());
        };
        lhs_expr = l[2].clone();
        let Some(r) = le(&rhs_expr, N_COMPLEMENT.get(), 3) else {
            return Ok(cont());
        };
        rhs_expr = r[2].clone();
    }
    let Some(l) = le(&lhs_expr, N_BV_EXTRACT.get(), 4) else {
        return Ok(cont());
    };
    let (w_expr, lstart_expr, llen_expr, lhs_val) = (&l[0], &l[1], &l[2], &l[3]);
    let Some(lstart) = nat_value(m, lstart_expr)? else {
        return Ok(cont());
    };
    let Some(llen) = nat_value(m, llen_expr)? else {
        return Ok(cont());
    };
    let Some(r) = le(&rhs_expr, N_BV_EXTRACT.get(), 4) else {
        return Ok(cont());
    };
    let (rstart_expr, rlen_expr, rhs_val) = (&r[1], &r[2], &r[3]);
    let Some(rstart) = nat_value(m, rstart_expr)? else {
        return Ok(cont());
    };
    let Some(rlen) = nat_value(m, rlen_expr)? else {
        return Ok(cont());
    };
    if !eqv(lhs_val, rhs_val) || lstart != rstart.add(&rlen) {
        return Ok(cont());
    }
    let new_len_expr = nat_e(&llen.add(&rlen));
    let extract = extract(w_expr, rstart_expr, &new_len_expr, lhs_val);
    let body = if not {
        bv_mk_complement(extract, new_len_expr.clone())
    } else {
        extract
    };
    let expr = cast(&new_len_expr, &eq_refl(m, &new_len_expr)?, &body);
    let thm = if not {
        T_NOT_EXTRACT_APPEND_NOT_EXTRACT.get()
    } else {
        T_EXTRACT_APPEND_EXTRACT.get()
    };
    let h = eq_refl(m, lstart_expr)?;
    let proof = app(
        c(thm),
        &[
            w_expr,
            lstart_expr,
            rstart_expr,
            rlen_expr,
            llen_expr,
            lhs_val,
            &h,
        ],
    );
    Ok(visit(expr, proof))
}

/// `bv_concat_extract`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_concat_extract",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:1006",
    keys = "c:HAppend.hAppend:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * c:BitVec.extractLsb':4 * * * * c:BitVec.extractLsb':4 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_concat_extract",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_concat_extract(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    concat_extract(m, &e, false)
}

/// `bv_concat_not_extract`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_concat_not_extract",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:1035",
    keys = "c:HAppend.hAppend:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * c:Complement.complement:3 c:BitVec:1 * * c:BitVec.extractLsb':4 * * * * c:Complement.complement:3 c:BitVec:1 * * c:BitVec.extractLsb':4 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_concat_not_extract",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_concat_not_extract(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    concat_extract(m, &e, true)
}

/// `bv_elim_setWidth`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_elim_setWidth",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:1067",
    keys = "c:BitVec.setWidth:3 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_elim_setWidth",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_elim_set_width(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BV_SET_WIDTH.get(), 3) else {
        return Ok(cont());
    };
    let (old_width_expr, new_width_expr, target_expr) = (&a[0], &a[1], &a[2]);
    let Some(old_width) = nat_value(m, old_width_expr)? else {
        return Ok(cont());
    };
    let Some(new_width) = nat_value(m, new_width_expr)? else {
        return Ok(cont());
    };
    if new_width <= old_width {
        let expr = extract(
            old_width_expr,
            &nat_e(&small(0)),
            new_width_expr,
            target_expr,
        );
        let h = nat_mk_decide_proof_le(new_width_expr.clone(), old_width_expr.clone());
        let proof = app(
            c(T_SET_WIDTH_EQ_EXTRACT.get()),
            &[old_width_expr, target_expr, new_width_expr, &h],
        );
        Ok(visit(expr, proof))
    } else {
        let final_width = new_width.sub(&old_width);
        let lhs = bv_e(&final_width, &of_nat(&final_width, &small(0)));
        let concat = bv_mk_append(
            lhs,
            target_expr.clone(),
            nat_e(&final_width),
            old_width_expr.clone(),
            nat_e(&final_width.add(&old_width)),
        );
        let expr = cast(new_width_expr, &eq_refl(m, new_width_expr)?, &concat);
        let h = nat_mk_decide_proof_le(old_width_expr.clone(), new_width_expr.clone());
        let proof = app(
            c(T_SET_WIDTH_EQ_APPEND.get()),
            &[old_width_expr, target_expr, new_width_expr, &h],
        );
        Ok(visit(expr, proof))
    }
}

/// `bv_elim_signExtend`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_elim_signExtend",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:1112",
    keys = "c:BitVec.signExtend:3 * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_elim_signExtend",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_elim_sign_extend(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BV_SIGN_EXTEND.get(), 3) else {
        return Ok(cont());
    };
    let (old_width_expr, new_width_expr, target_expr) = (&a[0], &a[1], &a[2]);
    let Some(old_width) = nat_value(m, old_width_expr)? else {
        return Ok(cont());
    };
    let Some(new_width) = nat_value(m, new_width_expr)? else {
        return Ok(cont());
    };
    if new_width <= old_width {
        let expr = extract(
            old_width_expr,
            &nat_e(&small(0)),
            new_width_expr,
            target_expr,
        );
        let h = nat_mk_decide_proof_le(new_width_expr.clone(), old_width_expr.clone());
        let proof = app(
            c(T_SIGN_EXTEND_ELIM_Q.get()),
            &[old_width_expr, target_expr, new_width_expr, &h],
        );
        Ok(visit(expr, proof))
    } else {
        let msb = app(c(N_BV_MSB.get()), &[old_width_expr, target_expr]);
        let final_width = new_width.sub(&old_width);
        let final_width_expr = nat_e(&final_width);
        let lhs = app(
            cl(N_COND.get(), &[l1()]),
            &[
                &bv_ty(&final_width_expr),
                &msb,
                &bv_e(&final_width, &minus_one(&final_width)),
                &bv_e(&final_width, &of_nat(&final_width, &small(0))),
            ],
        );
        let concat = bv_mk_append(
            lhs,
            target_expr.clone(),
            final_width_expr,
            old_width_expr.clone(),
            nat_e(&final_width.add(&old_width)),
        );
        let expr = cast(new_width_expr, &eq_refl(m, new_width_expr)?, &concat);
        let h = nat_mk_decide_proof_le(old_width_expr.clone(), new_width_expr.clone());
        let proof = app(
            c(T_SIGN_EXTEND_ELIM.get()),
            &[old_width_expr, target_expr, new_width_expr, &h],
        );
        Ok(visit(expr, proof))
    }
}

/// `bv_extract_concat`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_extract_concat",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:1165",
    keys = "c:BitVec.extractLsb':4 * * * c:HAppend.hAppend:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.bv_extract_concat",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn bv_extract_concat(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    let Some(a) = le(&e, N_BV_EXTRACT.get(), 4) else {
        return Ok(cont());
    };
    let (start_expr, len_expr, target_expr) = (&a[1], &a[2], &a[3]);
    let Some(t) = le(target_expr, N_HAPPEND.get(), 6) else {
        return Ok(cont());
    };
    let (lhs_type_expr, rhs_type_expr, lhs_expr, rhs_expr) = (&t[0], &t[1], &t[4], &t[5]);
    let Some(lt) = le(lhs_type_expr, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let Some(rt) = le(rhs_type_expr, N_BITVEC.get(), 1) else {
        return Ok(cont());
    };
    let (lhs_width_expr, rhs_width_expr) = (&lt[0], &rt[0]);
    let Some(start) = nat_value(m, start_expr)? else {
        return Ok(cont());
    };
    let Some(len) = nat_value(m, len_expr)? else {
        return Ok(cont());
    };
    let Some(rhs_width) = nat_value(m, rhs_width_expr)? else {
        return Ok(cont());
    };
    if start.add(&len) <= rhs_width {
        let expr = extract(rhs_width_expr, start_expr, len_expr, rhs_expr);
        let h = nat_mk_decide_proof_le(nat_e(&start.add(&len)), rhs_width_expr.clone());
        let proof = app(
            c(T_EXTRACT_APPEND_OF_ADD_LE.get()),
            &[
                lhs_width_expr,
                rhs_width_expr,
                lhs_expr,
                rhs_expr,
                start_expr,
                len_expr,
                &h,
            ],
        );
        Ok(visit(expr, proof))
    } else if rhs_width <= start {
        let expr = extract(
            lhs_width_expr,
            &nat_e(&start.sub(&rhs_width)),
            len_expr,
            lhs_expr,
        );
        let h = nat_mk_decide_proof_le(rhs_width_expr.clone(), start_expr.clone());
        let proof = app(
            c(T_EXTRACT_APPEND_OF_LE.get()),
            &[
                lhs_width_expr,
                rhs_width_expr,
                lhs_expr,
                rhs_expr,
                start_expr,
                len_expr,
                &h,
            ],
        );
        Ok(visit(expr, proof))
    } else {
        // the extraction is not limited to one side
        Ok(cont())
    }
}

/// `extract_add` and `extract_mul` (`mul`): an extraction from bit 0 distributed over the
/// operation.
fn extract_arith(m: &mut SimpM<'_>, e: &Expr, mul: bool) -> R<Step> {
    let Some(a) = le(e, N_BV_EXTRACT.get(), 4) else {
        return Ok(cont());
    };
    let (width_expr, start_expr, len_expr, target_expr) = (&a[0], &a[1], &a[2], &a[3]);
    let op = if mul { N_HMUL.get() } else { N_HADD.get() };
    let Some(t) = le(target_expr, op, 6) else {
        return Ok(cont());
    };
    let (lhs_expr, rhs_expr) = (&t[4], &t[5]);
    let Some(start) = nat_value(m, start_expr)? else {
        return Ok(cont());
    };
    let Some(len) = nat_value(m, len_expr)? else {
        return Ok(cont());
    };
    let Some(width) = nat_value(m, width_expr)? else {
        return Ok(cont());
    };
    if !(start.is_zero() && len <= width) {
        return Ok(cont());
    }
    let new_lhs = extract(width_expr, start_expr, len_expr, lhs_expr);
    let new_rhs = extract(width_expr, start_expr, len_expr, rhs_expr);
    let (expr, thm) = if mul {
        let expr = crate::meta::app_builder::mk_mul(meta(m), new_lhs, new_rhs)?;
        (expr, T_EXTRACT_MUL.get())
    } else {
        (
            bv_mk_add(new_lhs, new_rhs, len_expr.clone()),
            T_EXTRACT_ADD.get(),
        )
    };
    let h = nat_mk_decide_proof_le(len_expr.clone(), width_expr.clone());
    let proof = app(c(thm), &[width_expr, len_expr, lhs_expr, rhs_expr, &h]);
    Ok(visit(expr, proof))
}

/// `extract_add`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.extract_add",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:1205",
    keys = "c:BitVec.extractLsb':4 * * * c:HAdd.hAdd:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.extract_add",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn extract_add(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    extract_arith(m, &e, false)
}

/// `extract_mul`.
#[lean_obj::builtin_simproc(
    decl = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.extract_mul",
    lean_src = "Lean/Meta/Tactic/BVDecide/Normalize/Simproc.lean:1227",
    keys = "c:BitVec.extractLsb':4 * * * c:HMul.hMul:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
    sets = "bv_normalize"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Simproc.0.Lean.Meta.Tactic.BVDecide.Normalize.extract_mul",
    monad = MetaSimpM,
    boxed,
    red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn extract_mul(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
    extract_arith(m, &e, true)
}
