//! Port of Lean v4.37.0's bv_decide reflection (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0):
//! `src/Lean/Meta/Tactic/BVDecide/Reflect/{ReifiedBVExpr, ReifiedBVPred, ReifiedBVLogical,
//! ReifiedLemmas, SatAtBVLogical, Reify}.lean`, with `Reflect/Basic.lean`'s `evalsAtAtoms`
//! caches and `LemmaM.with*Cache`.
//!
//! The reified terms carry lazy proofs (`ReifyM (Option Expr)` / `ReifyM Expr` actions): built
//! here as Rust closures through lean-obj's `ReifyFamily` handles, run with `Closure::call`
//! whoever built them. `checkFunAtom` (uninterpreted-function atoms, `uf := true` only) stays
//! Lean's, called compiled.

use super::basic::{
    lemma_add_lemma, lookup, mk_bool_atom_wrapper, simplify_binary_proof, simplify_binary_proof_q,
    simplify_ternary_proof, with_bv_expr_cache, with_bv_logical_cache, with_bv_pred_cache,
};
use crate::core::rt::trace::MetaStack;
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::lit_values::{get_bitvec_value, get_nat_value};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    ReifiedBVExpr, ReifiedBVExprApi, ReifiedBVLogical, ReifiedBVLogicalApi, ReifiedBVPred,
    ReifiedBVPredApi, SatAtBVLogical, SatAtBVLogicalApi, StateApi,
};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBinOp, BVBinPred, BVExpr, BVExprApi, BVLogicalExpr, BVLogicalExprApi, BVPred, BVPredApi,
    BVUnOp, BVUnOpApi, Gate,
};
use lean_types::monad::{LemmaM, ReifyFamily, ReifyM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;

type Res<T> = Result<T, Exception>;
type Logic = BVLogicalExpr;

crate::name! {
    BITVEC_OF_BOOL = "BitVec.ofBool",
    META_TACTIC_BV = "Meta.Tactic.bv",
    BEQ_BEQ = "BEq.beq",
    BITVEC = "BitVec",
    BOOL = "Bool",
    BVLOGICAL_CONST = "Std.Tactic.BVDecide.BVLogicalExpr.const",
    BVLOGICAL_GATE = "Std.Tactic.BVDecide.BVLogicalExpr.gate",
    BVLOGICAL_ITE = "Std.Tactic.BVDecide.BVLogicalExpr.ite",
    BVLOGICAL_LITERAL = "Std.Tactic.BVDecide.BVLogicalExpr.literal",
    BVLOGICAL_NOT = "Std.Tactic.BVDecide.BVLogicalExpr.not",
    BOOL_NOT = "Bool.not",
    BOOL_OR = "Bool.or",
    BOOL_TRUE = "Bool.true",
    BVEXPR_APPEND = "Std.Tactic.BVDecide.BVExpr.append",
    BVEXPR_ARITHSHIFTRIGHT = "Std.Tactic.BVDecide.BVExpr.arithShiftRight",
    BVEXPR_BIN = "Std.Tactic.BVDecide.BVExpr.bin",
    BVEXPR_CONST = "Std.Tactic.BVDecide.BVExpr.const",
    BVEXPR_EVAL = "Std.Tactic.BVDecide.BVExpr.eval",
    BVEXPR_EXTRACT = "Std.Tactic.BVDecide.BVExpr.extract",
    BVEXPR_REPLICATE = "Std.Tactic.BVDecide.BVExpr.replicate",
    BVEXPR_SHIFTLEFT = "Std.Tactic.BVDecide.BVExpr.shiftLeft",
    BVEXPR_SHIFTRIGHT = "Std.Tactic.BVDecide.BVExpr.shiftRight",
    BVEXPR_UN = "Std.Tactic.BVDecide.BVExpr.un",
    BVEXPR_VAR = "Std.Tactic.BVDecide.BVExpr.var",
    BVLOGICALEXPR_EVAL = "Std.Tactic.BVDecide.BVLogicalExpr.eval",
    BVLOGICALEXPR_SAT_AND = "Std.Tactic.BVDecide.BVLogicalExpr.sat_and",
    BVPRED_BIN = "Std.Tactic.BVDecide.BVPred.bin",
    BVPRED_GETLSBD = "Std.Tactic.BVDecide.BVPred.getLsbD",
    BVUNOP_ARITHSHIFTRIGHTCONST = "Std.Tactic.BVDecide.BVUnOp.arithShiftRightConst",
    BVUNOP_ROTATELEFT = "Std.Tactic.BVDecide.BVUnOp.rotateLeft",
    BVUNOP_ROTATERIGHT = "Std.Tactic.BVDecide.BVUnOp.rotateRight",
    EQ_REFL = "Eq.refl",
    EQ_TRANS = "Eq.trans",
    GATE_AND = "Std.Tactic.BVDecide.Gate.and",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ADD_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.add_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_AND_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.and_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_APPEND_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.append_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ARITHSHIFTRIGHT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.arithShiftRight_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ARITHSHIFTRIGHTNAT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.arithShiftRightNat_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_BEQ_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.beq_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_CLZ_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.clz_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_COND_FALSE = "Std.Tactic.BVDecide.Reflect.BitVec.cond_false",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_COND_TRUE = "Std.Tactic.BVDecide.Reflect.BitVec.cond_true",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_CPOP_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.cpop_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_EXTRACT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.extract_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_GETLSBD_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.getLsbD_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_MUL_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.mul_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_NOT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.not_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_OFBOOL_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.ofBool_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_REPLICATE_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.replicate_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_REVERSE_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.reverse_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ROTATELEFT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.rotateLeft_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ROTATERIGHT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.rotateRight_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_SHIFTLEFT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.shiftLeft_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_SHIFTRIGHT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.shiftRight_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_UDIV_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.udiv_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ULT_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.ult_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_UMOD_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.umod_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BITVEC_XOR_CONGR = "Std.Tactic.BVDecide.Reflect.BitVec.xor_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BOOL_AND_CONGR = "Std.Tactic.BVDecide.Reflect.Bool.and_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BOOL_BEQ_CONGR = "Std.Tactic.BVDecide.Reflect.Bool.beq_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BOOL_COND_CONGR = "Std.Tactic.BVDecide.Reflect.Bool.cond_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BOOL_FALSE_OF_EQ_TRUE_OF_EQ_FALSE = "Std.Tactic.BVDecide.Reflect.Bool.false_of_eq_true_of_eq_false",
    STD_TACTIC_BVDECIDE_REFLECT_BOOL_LEMMA_CONGR = "Std.Tactic.BVDecide.Reflect.Bool.lemma_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BOOL_NOT_CONGR = "Std.Tactic.BVDecide.Reflect.Bool.not_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BOOL_OR_CONGR = "Std.Tactic.BVDecide.Reflect.Bool.or_congr",
    STD_TACTIC_BVDECIDE_REFLECT_BOOL_XOR_CONGR = "Std.Tactic.BVDecide.Reflect.Bool.xor_congr",
    P_BITVEC_OF_NAT = "BitVec.ofNat",
    P_HAND = "HAnd.hAnd",
    P_HXOR = "HXor.hXor",
    P_HADD = "HAdd.hAdd",
    P_HMUL = "HMul.hMul",
    P_HDIV = "HDiv.hDiv",
    P_HMOD = "HMod.hMod",
    P_COMPLEMENT = "Complement.complement",
    P_HSHIFT_LEFT = "HShiftLeft.hShiftLeft",
    P_HSHIFT_RIGHT = "HShiftRight.hShiftRight",
    P_SSHIFT_RIGHT = "BitVec.sshiftRight",
    P_SSHIFT_RIGHT_Q = "BitVec.sshiftRight'",
    P_HAPPEND = "HAppend.hAppend",
    P_REPLICATE = "BitVec.replicate",
    P_EXTRACT_LSB_Q = "BitVec.extractLsb'",
    P_ROTATE_LEFT = "BitVec.rotateLeft",
    P_ROTATE_RIGHT = "BitVec.rotateRight",
    P_COND = "cond",
    P_REVERSE = "BitVec.reverse",
    P_CLZ = "BitVec.clz",
    P_CPOP = "BitVec.cpop",
    P_NAT = "Nat",
    P_ULT = "BitVec.ult",
    P_GET_LSBD = "BitVec.getLsbD",
    P_BOOL_FALSE = "Bool.false",
    P_FALSE = "False",
    P_TRUE = "True",
    P_EQ_MPR = "Eq.mpr",
    P_BOOL_FALSE_EQ_TRUE = "Bool.false_eq_true",
    P_BOOL_AND = "Bool.and",
    P_BOOL_XOR = "Bool.xor",
    P_EQ = "Eq",
    BITVEC_OF_NAT_LIT = "BitVec.ofNat",
}

// ----- Plumbing

fn c(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

fn l1() -> Level {
    Level::succ(Level::zero())
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn nat(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

fn nat_u(n: u64) -> Expr {
    nat(&Nat::from_u64(n))
}

fn le(e: &Expr, f: &Name, n: usize) -> Option<Vec<Expr>> {
    let (h, args) = spine(e);
    app_of(&h, &args, f, n).map(|a| a.to_vec())
}

/// The `SymM` layer of a `ReifyM` handle.
fn sym<'b, 'a>(m: &'b mut ReifyM<'a>) -> &'b mut SymM<'a> {
    super::basic::reify_sym(m)
}

fn share(m: &mut ReifyM<'_>, e: Expr) -> Res<Expr> {
    crate::sym::sym_m::share(sym(m), e)
}

/// A do-block `match_expr e with`: `instantiateMVarsIfMVarApp e`.
fn match_discr<'a, M: MetaStack<'a>>(m: &mut M, e: &Expr) -> Expr {
    use crate::meta::basic::MetaOps;
    if matches!(
        crate::data::vocab::expr::get_app_fn(e).view(),
        ExprView::Mvar { .. }
    ) {
        m.meta_m_mut().instantiate_mvars(e.clone())
    } else {
        e.clone()
    }
}

fn opt(e: Option<Expr>) -> lean_types::Option<Expr> {
    match e {
        Some(e) => lean_types::Option::some(e),
        None => lean_types::Option::none(),
    }
}

/// A lazy proof: `f` as a `ReifyM (Option Expr)` action. Thread-local (spec 003 FR13): the
/// reification runs it on its own thread, and the expressions it captures are not `Send`.
fn proof_closure(f: impl Fn(&mut ReifyM<'_>) -> Res<Option<Expr>> + 'static) -> Obj {
    Closure::from_monadic_fn_local::<ReifyFamily>(0, move |m, _| match f(m) {
        Ok(v) => Ok(opt(v).into_obj()),
        Err(e) => Err(e.into_obj()),
    })
    .into_obj()
}

/// A lazy satisfiability proof: `f` as a `ReifyM Expr` action, thread-local as
/// [`proof_closure`].
fn sat_closure(f: impl Fn(&mut ReifyM<'_>) -> Res<Expr> + 'static) -> Obj {
    Closure::from_monadic_fn_local::<ReifyFamily>(0, move |m, _| match f(m) {
        Ok(v) => Ok(v.into_obj()),
        Err(e) => Err(e.into_obj()),
    })
    .into_obj()
}

/// `pure none` as a lazy proof (the term holds definitionally).
fn pure_none() -> Obj {
    proof_closure(|_| Ok(None))
}

/// Runs a stored `ReifyM (Option Expr)` action.
fn run_proof(m: &mut ReifyM<'_>, clo: &Obj) -> Res<Option<Expr>> {
    match Closure::from_obj(clo.clone()).call(m, Vec::new()) {
        Ok(o) => Ok(lean_types::Option::<Expr>::from_obj(o).get().cloned()),
        Err(e) => Err(Exception::from_obj(e)),
    }
}

/// Runs a stored `ReifyM Expr` action.
fn run_sat(m: &mut ReifyM<'_>, clo: &Obj) -> Res<Expr> {
    match Closure::from_obj(clo.clone()).call(m, Vec::new()) {
        Ok(o) => Ok(Expr::from_obj(o)),
        Err(e) => Err(Exception::from_obj(e)),
    }
}

/// `ReifyM.atomsAssignmentExpr` (compiled).
fn atoms_assignment_expr(m: &mut ReifyM<'_>) -> Res<Expr> {
    crate::sym::bv_decide::reflect::basic::atoms_assignment_expr(m)
}

/// The `evalsAtAtoms` cache shared by the three reified kinds (Reflect/Basic.lean).
fn evals_at_atoms(m: &mut ReifyM<'_>, original: &Expr, proof: &Obj) -> Res<Option<Expr>> {
    let key = ExprPtr::mk(original.clone());
    if let Some(hit) = m.with_state(|s| s.evals_at_cache().get(&key).cloned()) {
        return Ok(hit.get().cloned());
    }
    let p = run_proof(m, proof)?;
    let entry = opt(p.clone());
    // In place: the cache (a `Std.HashMap`, field 3 on >= v4.36, field 2 on <= v4.35) taken out of the exclusive state.
    m.state().update(|s| {
        crate::core::rt::fields::modify_field_as(
            s,
            3,
            |s| s.evals_at_cache(),
            |c| c.insert(key, entry),
        )
    });
    Ok(p)
}

/// `ReifiedBVExpr.evalsAtAtoms reified`.
pub fn bv_expr_evals_at_atoms(m: &mut ReifyM<'_>, r: &ReifiedBVExpr) -> Res<Option<Expr>> {
    evals_at_atoms(m, r.original_expr(), r.evals_at_atoms_prime())
}

/// `ReifiedBVPred.evalsAtAtoms reified`.
pub fn bv_pred_evals_at_atoms(m: &mut ReifyM<'_>, r: &ReifiedBVPred) -> Res<Option<Expr>> {
    evals_at_atoms(m, r.original_expr(), r.evals_at_atoms_prime())
}

/// `ReifiedBVLogical.evalsAtAtoms reified`.
pub fn bv_logical_evals_at_atoms(m: &mut ReifyM<'_>, r: &ReifiedBVLogical) -> Res<Option<Expr>> {
    evals_at_atoms(m, r.original_expr(), r.evals_at_atoms_prime())
}

// ----- ReifiedBVExpr.lean

/// `ReifiedBVExpr.mkEvalExpr w expr`: `BVExpr.eval atoms expr`.
pub fn bv_expr_mk_eval_expr(m: &mut ReifyM<'_>, w: &Nat, expr: &Expr) -> Res<Expr> {
    let atoms = atoms_assignment_expr(m)?;
    share(m, app(c(BVEXPR_EVAL.get()), &[&nat(w), &atoms, expr]))
}

/// `ReifiedBVExpr.mkBVRefl w expr`.
pub fn mk_bv_refl(w: &Nat, expr: &Expr) -> Expr {
    let ty = Expr::app(c(BITVEC.get()), nat(w));
    app(
        Expr::r#const(
            EQ_REFL.get().clone(),
            lean_types::List::cons(l1(), lean_types::List::nil()),
        ),
        &[&ty, expr],
    )
}

/// `ReifiedBVExpr.getNatOrBvValue? ty expr`.
pub fn get_nat_or_bv_value_q(m: &mut ReifyM<'_>, ty: &Expr, expr: &Expr) -> Option<Nat> {
    let t = match_discr(m, ty);
    if le(&t, P_NAT.get(), 0).is_some() {
        return get_nat_value(expr);
    }
    if le(&t, BITVEC.get(), 1).is_some() {
        return get_bitvec_value(expr).map(|v| v.val().to_fin().val().clone());
    }
    None
}

/// `toExpr (val : BitVec w)`.
fn bv_lit(w: &Nat, val: &lean_types::init::prelude::BitVec) -> Expr {
    app(
        c(BITVEC_OF_NAT_LIT.get()),
        &[&nat(w), &nat(val.to_fin().val())],
    )
}

/// `ReifiedBVExpr.mkBVConst val`.
pub fn mk_bv_const(
    m: &mut ReifyM<'_>,
    w: &Nat,
    val: &lean_types::init::prelude::BitVec,
) -> Res<ReifiedBVExpr> {
    let bv_expr = BVExpr::r#const(w.clone(), val.clone());
    let expr = share(m, app(c(BVEXPR_CONST.get()), &[&nat(w), &bv_lit(w, val)]))?;
    let synthetic_orig = share(m, bv_lit(w, val))?;
    Ok(ReifiedBVExpr::mk(
        w.clone(),
        bv_expr,
        synthetic_orig,
        pure_none(),
        expr,
    ))
}

// ----- ReifiedBVPred.lean

/// `ReifiedBVPred.mkBinPred lhs rhs lhsExpr rhsExpr pred origExpr`.
pub fn mk_bin_pred(
    m: &mut ReifyM<'_>,
    lhs: &ReifiedBVExpr,
    rhs: &ReifiedBVExpr,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    pred: BVBinPred,
    orig_expr: &Expr,
) -> Res<Option<ReifiedBVPred>> {
    if lhs.width() != rhs.width() {
        return Ok(None);
    }
    let congr_thm = match pred {
        BVBinPred::Eq => STD_TACTIC_BVDECIDE_REFLECT_BITVEC_BEQ_CONGR.get(),
        BVBinPred::Ult => STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ULT_CONGR.get(),
    };
    let bv_pred = BVPred::bin(
        lhs.width().clone(),
        lhs.bv_expr().clone(),
        pred,
        rhs.bv_expr().clone(),
    );
    let expr = share(
        m,
        app(
            c(BVPRED_BIN.get()),
            &[
                &nat(lhs.width()),
                lhs.expr(),
                &super::basic::to_expr_bv_bin_pred(pred),
                rhs.expr(),
            ],
        ),
    )?;
    let (lhs2, rhs2, le2, re2) = (lhs.clone(), rhs.clone(), lhs_expr.clone(), rhs_expr.clone());
    let congr_thm = congr_thm.clone();
    let proof = proof_closure(move |m| {
        let lhs_eval = bv_expr_mk_eval_expr(m, lhs2.width(), lhs2.expr())?;
        let rhs_eval = bv_expr_mk_eval_expr(m, rhs2.width(), rhs2.expr())?;
        let lhs_proof = bv_expr_evals_at_atoms(m, &lhs2)?;
        let rhs_proof = bv_expr_evals_at_atoms(m, &rhs2)?;
        let w = lhs2.width().clone();
        let Some((lp, rp)) = simplify_binary_proof(
            |e| mk_bv_refl(&w, e),
            &lhs_eval,
            lhs_proof,
            &rhs_eval,
            rhs_proof,
        ) else {
            return Ok(None);
        };
        Ok(Some(app(
            c(&congr_thm),
            &[
                &nat(lhs2.width()),
                &le2,
                &re2,
                &lhs_eval,
                &rhs_eval,
                &lp,
                &rp,
            ],
        )))
    });
    Ok(Some(ReifiedBVPred::mk(
        bv_pred,
        orig_expr.clone(),
        proof,
        expr,
    )))
}

/// `ReifiedBVPred.mkGetLsbD sub subExpr idx origExpr`.
pub fn mk_get_lsb_d(
    m: &mut ReifyM<'_>,
    sub: &ReifiedBVExpr,
    sub_expr: &Expr,
    idx: &Nat,
    orig_expr: &Expr,
) -> Res<ReifiedBVPred> {
    let bv_pred = BVPred::get_lsb_d(sub.width().clone(), sub.bv_expr().clone(), idx.clone());
    let idx_expr = nat(idx);
    let expr = share(
        m,
        app(
            c(BVPRED_GETLSBD.get()),
            &[&nat(sub.width()), sub.expr(), &idx_expr],
        ),
    )?;
    let (sub2, se2, ie2) = (sub.clone(), sub_expr.clone(), idx_expr.clone());
    let proof = proof_closure(move |m| {
        let Some(sub_proof) = bv_expr_evals_at_atoms(m, &sub2)? else {
            return Ok(None);
        };
        let sub_eval = bv_expr_mk_eval_expr(m, sub2.width(), sub2.expr())?;
        Ok(Some(app(
            c(STD_TACTIC_BVDECIDE_REFLECT_BITVEC_GETLSBD_CONGR.get()),
            &[&ie2, &nat(sub2.width()), &se2, &sub_eval, &sub_proof],
        )))
    });
    Ok(ReifiedBVPred::mk(bv_pred, orig_expr.clone(), proof, expr))
}

// ----- ReifiedBVLogical.lean

/// `ReifiedBVLogical.mkRefl expr`.
pub fn logical_mk_refl(expr: &Expr) -> Expr {
    app(
        Expr::r#const(
            EQ_REFL.get().clone(),
            lean_types::List::cons(l1(), lean_types::List::nil()),
        ),
        &[&c(BOOL.get()), expr],
    )
}

/// `ReifiedBVLogical.mkTrans x y z hxy hyz`.
pub fn logical_mk_trans(x: &Expr, y: &Expr, z: &Expr, hxy: &Expr, hyz: &Expr) -> Expr {
    app(
        Expr::r#const(
            EQ_TRANS.get().clone(),
            lean_types::List::cons(l1(), lean_types::List::nil()),
        ),
        &[&c(BOOL.get()), x, y, z, hxy, hyz],
    )
}

/// `ReifiedBVLogical.mkEvalExpr expr`: `BVLogicalExpr.eval atoms expr`.
pub fn logical_mk_eval_expr(m: &mut ReifyM<'_>, expr: &Expr) -> Res<Expr> {
    let atoms = atoms_assignment_expr(m)?;
    share(m, app(c(BVLOGICALEXPR_EVAL.get()), &[&atoms, expr]))
}

fn bool_lit(b: bool) -> Expr {
    c(if b {
        BOOL_TRUE.get()
    } else {
        P_BOOL_FALSE.get()
    })
}

/// `ReifiedBVLogical.mkBoolConst val`.
pub fn mk_bool_const(m: &mut ReifyM<'_>, val: bool) -> Res<ReifiedBVLogical> {
    let bool_expr = Logic::r#const(val);
    let expr = share(m, Expr::app(c(BVLOGICAL_CONST.get()), bool_lit(val)))?;
    let synthetic_orig = share(m, bool_lit(val))?;
    Ok(ReifiedBVLogical::mk(
        bool_expr,
        synthetic_orig,
        pure_none(),
        expr,
    ))
}

/// `ReifiedBVLogical.mkGate lhs rhs lhsExpr rhsExpr gate origExpr`.
pub fn mk_gate(
    m: &mut ReifyM<'_>,
    lhs: &ReifiedBVLogical,
    rhs: &ReifiedBVLogical,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    gate: Gate,
    orig_expr: &Expr,
) -> Res<ReifiedBVLogical> {
    let congr_thm = match gate {
        Gate::And => STD_TACTIC_BVDECIDE_REFLECT_BOOL_AND_CONGR.get(),
        Gate::Xor => STD_TACTIC_BVDECIDE_REFLECT_BOOL_XOR_CONGR.get(),
        Gate::Beq => STD_TACTIC_BVDECIDE_REFLECT_BOOL_BEQ_CONGR.get(),
        Gate::Or => STD_TACTIC_BVDECIDE_REFLECT_BOOL_OR_CONGR.get(),
    }
    .clone();
    let bool_expr = Logic::gate(gate, lhs.bv_expr().clone(), rhs.bv_expr().clone());
    let expr = share(
        m,
        app(
            c(BVLOGICAL_GATE.get()),
            &[&super::basic::to_expr_gate(gate), lhs.expr(), rhs.expr()],
        ),
    )?;
    let (l2, r2, le2, re2) = (lhs.clone(), rhs.clone(), lhs_expr.clone(), rhs_expr.clone());
    let proof = proof_closure(move |m| {
        let lhs_eval = logical_mk_eval_expr(m, l2.expr())?;
        let rhs_eval = logical_mk_eval_expr(m, r2.expr())?;
        let lhs_proof = bv_logical_evals_at_atoms(m, &l2)?;
        let rhs_proof = bv_logical_evals_at_atoms(m, &r2)?;
        let Some((lp, rp)) =
            simplify_binary_proof(logical_mk_refl, &lhs_eval, lhs_proof, &rhs_eval, rhs_proof)
        else {
            return Ok(None);
        };
        Ok(Some(app(
            c(&congr_thm),
            &[&le2, &re2, &lhs_eval, &rhs_eval, &lp, &rp],
        )))
    });
    Ok(ReifiedBVLogical::mk(
        bool_expr,
        orig_expr.clone(),
        proof,
        expr,
    ))
}

/// `ReifiedBVLogical.mkNot sub subExpr origExpr`.
pub fn mk_not(
    m: &mut ReifyM<'_>,
    sub: &ReifiedBVLogical,
    sub_expr: &Expr,
    orig_expr: &Expr,
) -> Res<ReifiedBVLogical> {
    let bool_expr = Logic::not(sub.bv_expr().clone());
    let expr = share(m, Expr::app(c(BVLOGICAL_NOT.get()), sub.expr().clone()))?;
    let (s2, se2) = (sub.clone(), sub_expr.clone());
    let proof = proof_closure(move |m| {
        let Some(sub_proof) = bv_logical_evals_at_atoms(m, &s2)? else {
            return Ok(None);
        };
        let sub_eval = logical_mk_eval_expr(m, s2.expr())?;
        Ok(Some(app(
            c(STD_TACTIC_BVDECIDE_REFLECT_BOOL_NOT_CONGR.get()),
            &[&se2, &sub_eval, &sub_proof],
        )))
    });
    Ok(ReifiedBVLogical::mk(
        bool_expr,
        orig_expr.clone(),
        proof,
        expr,
    ))
}

/// `ReifiedBVLogical.mkIte discr lhs rhs discrExpr lhsExpr rhsExpr origExpr`.
#[allow(clippy::too_many_arguments)]
pub fn mk_ite(
    m: &mut ReifyM<'_>,
    discr: &ReifiedBVLogical,
    lhs: &ReifiedBVLogical,
    rhs: &ReifiedBVLogical,
    discr_expr: &Expr,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    orig_expr: &Expr,
) -> Res<ReifiedBVLogical> {
    let bool_expr = Logic::ite(
        discr.bv_expr().clone(),
        lhs.bv_expr().clone(),
        rhs.bv_expr().clone(),
    );
    let expr = share(
        m,
        app(
            c(BVLOGICAL_ITE.get()),
            &[discr.expr(), lhs.expr(), rhs.expr()],
        ),
    )?;
    let (d2, l2, r2) = (discr.clone(), lhs.clone(), rhs.clone());
    let (de2, le2, re2) = (discr_expr.clone(), lhs_expr.clone(), rhs_expr.clone());
    let proof = proof_closure(move |m| {
        let d_eval = logical_mk_eval_expr(m, d2.expr())?;
        let l_eval = logical_mk_eval_expr(m, l2.expr())?;
        let r_eval = logical_mk_eval_expr(m, r2.expr())?;
        let d_proof = bv_logical_evals_at_atoms(m, &d2)?;
        let l_proof = bv_logical_evals_at_atoms(m, &l2)?;
        let r_proof = bv_logical_evals_at_atoms(m, &r2)?;
        let Some((dp, lp, rp)) = simplify_ternary_proof(
            logical_mk_refl,
            &d_eval,
            d_proof,
            &l_eval,
            l_proof,
            &r_eval,
            r_proof,
        ) else {
            return Ok(None);
        };
        Ok(Some(app(
            c(STD_TACTIC_BVDECIDE_REFLECT_BOOL_COND_CONGR.get()),
            &[&de2, &le2, &re2, &d_eval, &l_eval, &r_eval, &dp, &lp, &rp],
        )))
    });
    Ok(ReifiedBVLogical::mk(
        bool_expr,
        orig_expr.clone(),
        proof,
        expr,
    ))
}

/// `ReifiedBVLogical.ofPred bvPred`.
pub fn of_pred(m: &mut ReifyM<'_>, bv_pred: &ReifiedBVPred) -> Res<ReifiedBVLogical> {
    let bool_expr = Logic::literal(bv_pred.bv_pred().clone());
    let expr = share(m, app(c(BVLOGICAL_LITERAL.get()), &[bv_pred.expr()]))?;
    let p2 = bv_pred.clone();
    let proof = proof_closure(move |m| bv_pred_evals_at_atoms(m, &p2));
    Ok(ReifiedBVLogical::mk(
        bool_expr,
        bv_pred.original_expr().clone(),
        proof,
        expr,
    ))
}

// ----- ReifiedLemmas.lean

/// `addCondLemmas discr atom lhs rhs discrExpr atomExpr lhsExpr rhsExpr`: the two lemmas
/// `!discr || atom == lhs` and `discr || atom == rhs` for an atom abstracting `cond`.
#[allow(clippy::too_many_arguments)]
pub fn add_cond_lemmas(
    m: &mut LemmaM<'_>,
    discr: &ReifiedBVLogical,
    atom: &ReifiedBVExpr,
    lhs: &ReifiedBVExpr,
    rhs: &ReifiedBVExpr,
    discr_expr: &Expr,
    atom_expr: &Expr,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
) -> Res<()> {
    let Some(t) = mk_cond_lemma(
        m.inner_mut(),
        discr,
        atom,
        lhs,
        discr_expr,
        atom_expr,
        lhs_expr,
        rhs_expr,
        true,
    )?
    else {
        return Ok(());
    };
    lemma_add_lemma(m, t);
    let Some(f) = mk_cond_lemma(
        m.inner_mut(),
        discr,
        atom,
        rhs,
        discr_expr,
        atom_expr,
        lhs_expr,
        rhs_expr,
        false,
    )?
    else {
        return Ok(());
    };
    lemma_add_lemma(m, f);
    Ok(())
}

/// `addCondLemmas.mkCondTrueLemma` (`branch = true`, `res = lhs`) and `mkCondFalseLemma`.
#[allow(clippy::too_many_arguments)]
fn mk_cond_lemma(
    m: &mut ReifyM<'_>,
    discr: &ReifiedBVLogical,
    atom: &ReifiedBVExpr,
    res_val: &ReifiedBVExpr,
    discr_expr: &Expr,
    atom_expr: &Expr,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    branch: bool,
) -> Res<Option<SatAtBVLogical>> {
    let res_expr = if branch { lhs_expr } else { rhs_expr };
    let lemma_name = if branch {
        STD_TACTIC_BVDECIDE_REFLECT_BITVEC_COND_TRUE.get()
    } else {
        STD_TACTIC_BVDECIDE_REFLECT_BITVEC_COND_FALSE.get()
    }
    .clone();
    // The left disjunct: `!discr` for the true branch, `discr` for the false one.
    let (left_expr, left) = if branch {
        let not_discr_expr = share(m, Expr::app(c(BOOL_NOT.get()), discr_expr.clone()))?;
        let not_discr = mk_not(m, discr, discr_expr, &not_discr_expr)?;
        (not_discr_expr, not_discr)
    } else {
        (discr_expr.clone(), discr.clone())
    };
    let beq = crate::meta::app_builder::exports::mk_app_m(
        m.meta_m_mut(),
        BEQ_BEQ.get().clone(),
        LArray::from_vec(vec![atom_expr.clone(), res_expr.clone()]),
    )?;
    let eq_bv_expr = share(m, beq)?;
    let Some(eq_bv_pred) = mk_bin_pred(
        m,
        atom,
        res_val,
        atom_expr,
        res_expr,
        BVBinPred::Eq,
        &eq_bv_expr,
    )?
    else {
        return Ok(None);
    };
    let eq_bv = of_pred(m, &eq_bv_pred)?;
    let or_expr = share(m, app(c(BOOL_OR.get()), &[&left_expr, &eq_bv_expr]))?;
    let imp = mk_gate(
        m,
        &left,
        &eq_bv,
        &left_expr,
        &eq_bv_expr,
        Gate::Or,
        &or_expr,
    )?;
    let imp2 = imp.clone();
    let width = res_val.width().clone();
    let (de, le2, re2, lft, eqe) = (
        discr_expr.clone(),
        lhs_expr.clone(),
        rhs_expr.clone(),
        left_expr.clone(),
        eq_bv_expr.clone(),
    );
    let proof = sat_closure(move |m| {
        let eval_expr = logical_mk_eval_expr(m, imp2.expr())?;
        let congr_proof =
            bv_logical_evals_at_atoms(m, &imp2)?.unwrap_or_else(|| logical_mk_refl(&eval_expr));
        let lemma_proof = app(c(&lemma_name), &[&nat(&width), &de, &le2, &re2]);
        let imp_expr = app(c(BOOL_OR.get()), &[&lft, &eqe]);
        Ok(app(
            c(STD_TACTIC_BVDECIDE_REFLECT_BOOL_LEMMA_CONGR.get()),
            &[&imp_expr, &eval_expr, &congr_proof, &lemma_proof],
        ))
    });
    Ok(Some(SatAtBVLogical::mk(
        imp.bv_expr().clone(),
        proof,
        imp.expr().clone(),
    )))
}

// ----- SatAtBVLogical.lean

/// `SatAtBVLogical.of hyp`: a hypothesis `t = true` as a satisfied reflected term.
pub fn sat_of(m: &mut LemmaM<'_>, hyp: &Hyp) -> Res<Option<SatAtBVLogical>> {
    let ty = match_discr(m, hyp.r#type());
    if le(&ty, P_FALSE.get(), 0).is_some() {
        // `false = true` from `False` (`Bool.false_eq_true : (false = true) = False`).
        let bv_expr = Logic::r#const(false);
        let value = hyp.value().clone();
        let proof = sat_closure(move |m| {
            let lhs =
                crate::meta::app_builder::mk_eq(m.meta_m_mut(), bool_lit(false), bool_lit(true))?;
            Ok(app(
                Expr::r#const(
                    P_EQ_MPR.get().clone(),
                    lean_types::List::cons(Level::zero(), lean_types::List::nil()),
                ),
                &[
                    &lhs,
                    &c(P_FALSE.get()),
                    &c(P_BOOL_FALSE_EQ_TRUE.get()),
                    &value,
                ],
            ))
        });
        let expr = Expr::app(c(BVLOGICAL_CONST.get()), bool_lit(false));
        return Ok(Some(SatAtBVLogical::mk(bv_expr, proof, expr)));
    }
    if le(&ty, P_TRUE.get(), 0).is_some() {
        let bv_expr = Logic::r#const(true);
        let proof = sat_closure(move |m| {
            crate::meta::app_builder::mk_eq_refl(m.meta_m_mut(), bool_lit(true))
        });
        let expr = Expr::app(c(BVLOGICAL_CONST.get()), bool_lit(true));
        return Ok(Some(SatAtBVLogical::mk(bv_expr, proof, expr)));
    }
    let Some(a) = le(&ty, P_EQ.get(), 3) else {
        return Ok(None);
    };
    let (alpha, lhs_expr, rhs_expr) = (&a[0], &a[1], &a[2]);
    if le(alpha, BOOL.get(), 0).is_none() || le(rhs_expr, BOOL_TRUE.get(), 0).is_none() {
        return Ok(None);
    }
    let Some(bv_logical) = logical_of(m, lhs_expr)? else {
        return Ok(None);
    };
    let (bl, le2, value) = (bv_logical.clone(), lhs_expr.clone(), hyp.value().clone());
    let proof = sat_closure(move |m| {
        let eval_logic = logical_mk_eval_expr(m, bl.expr())?;
        let eval_proof =
            bv_logical_evals_at_atoms(m, &bl)?.unwrap_or_else(|| logical_mk_refl(&eval_logic));
        Ok(logical_mk_trans(
            &eval_logic,
            &le2,
            &c(BOOL_TRUE.get()),
            &eval_proof,
            &value,
        ))
    });
    Ok(Some(SatAtBVLogical::mk(
        bv_logical.bv_expr().clone(),
        proof,
        bv_logical.expr().clone(),
    )))
}

/// `SatAtBVLogical.and x y`.
pub fn sat_and(m: &mut ReifyM<'_>, x: &SatAtBVLogical, y: &SatAtBVLogical) -> Res<SatAtBVLogical> {
    let bv_expr = Logic::gate(Gate::And, x.bv_expr().clone(), y.bv_expr().clone());
    let expr = share(
        m,
        app(
            c(BVLOGICAL_GATE.get()),
            &[&c(GATE_AND.get()), x.expr(), y.expr()],
        ),
    )?;
    let (x2, y2) = (x.clone(), y.clone());
    let proof = sat_closure(move |m| {
        let atoms = atoms_assignment_expr(m)?;
        let xs = run_sat(m, x2.sat_at_atoms())?;
        let ys = run_sat(m, y2.sat_at_atoms())?;
        Ok(app(
            c(BVLOGICALEXPR_SAT_AND.get()),
            &[x2.expr(), y2.expr(), &atoms, &xs, &ys],
        ))
    });
    Ok(SatAtBVLogical::mk(bv_expr, proof, expr))
}

/// `SatAtBVLogical.proveFalse x h`.
pub fn prove_false(m: &mut ReifyM<'_>, x: &SatAtBVLogical, h: &Expr) -> Res<Expr> {
    if m.with_state(|s| s.atoms().is_empty()) {
        let msg = crate::core::rt::message::of_str("Unable to identify any relevant atoms.");
        return crate::meta::imports::throw_error_meta(m.meta_m_mut(), msg);
    }
    let atoms_list = atoms_assignment_expr(m)?;
    let eval_expr = share(
        m,
        app(c(BVLOGICALEXPR_EVAL.get()), &[&atoms_list, x.expr()]),
    )?;
    let sat = run_sat(m, x.sat_at_atoms())?;
    Ok(app(
        c(STD_TACTIC_BVDECIDE_REFLECT_BOOL_FALSE_OF_EQ_TRUE_OF_EQ_FALSE.get()),
        &[&eval_expr, &sat, &Expr::app(h.clone(), atoms_list)],
    ))
}

// ----- Reify.lean

/// `isValidBitVecAtom e`: the width of a fixed-width bitvector term, when it is a safe one
/// (`isSafeBitVecWidth`: below 2^32).
pub fn is_valid_bit_vec_atom(m: &mut ReifyM<'_>, e: &Expr) -> Res<Option<Nat>> {
    let ty = crate::sym::infer_type::infer_type(sym(m), e.clone())?;
    let t = crate::sym::instantiate_mvars_s::instantiate_mvars_s(sym(m), ty)?;
    let Some(a) = le(&t, BITVEC.get(), 1) else {
        return Ok(None);
    };
    let Some(width) = get_nat_value(&a[0]) else {
        return Ok(None);
    };
    if !crate::env::safe_exponentiation::is_safe_bit_vec_width(&width) {
        return Ok(None);
    }
    Ok(Some(width))
}

/// `isValidBoolAtom e`.
pub fn is_valid_bool_atom(m: &mut ReifyM<'_>, e: &Expr) -> Res<bool> {
    let ty = crate::sym::infer_type::infer_type(sym(m), e.clone())?;
    Ok(crate::data::vocab::expr::is_const_of(&ty, BOOL.get()))
}

fn check_system(m: &mut LemmaM<'_>) -> Res<()> {
    crate::env::core_m_ops::check_system(
        m.meta_m_mut().inner_mut(),
        lean_obj::LString::new("bv_decide"),
    )?;
    Ok(())
}

/// `registerAtom e width synthetic`: the atom's reified variable; its sub-atoms (for
/// uninterpreted functions) are reified as well.
pub fn register_atom(
    m: &mut LemmaM<'_>,
    e: &Expr,
    width: &Nat,
    synthetic: bool,
) -> Res<ReifiedBVExpr> {
    // checkTheoryAtom
    let sub_atoms: Vec<Expr> = if synthetic || super::basic::is_atom(m.inner_mut(), e) {
        Vec::new()
    } else {
        match crate::sym::bv_decide::reflect::reify::entry_check_fun_atom(m, e.clone())?.get() {
            Some(subs) => subs.iter().cloned().collect(),
            None => Vec::new(),
        }
    };
    let ident = lookup(m.inner_mut(), e, width, synthetic)?;
    let expr = share(
        m.inner_mut(),
        app(c(BVEXPR_VAR.get()), &[&nat(width), &nat(&ident)]),
    )?;
    let reified = ReifiedBVExpr::mk(
        width.clone(),
        BVExpr::var(width.clone(), ident),
        expr.clone(),
        pure_none(),
        expr,
    );
    for sub in sub_atoms {
        if super::basic::is_atom(m.inner_mut(), &sub) {
            continue;
        }
        let wrapped = mk_bool_atom_wrapper(sym(m.inner_mut()), &sub)?;
        if super::basic::is_atom(m.inner_mut(), &wrapped) {
            continue;
        }
        if is_valid_bit_vec_atom(m.inner_mut(), &sub)?.is_some() {
            bv_expr_of(m, &sub)?;
        } else if is_valid_bool_atom(m.inner_mut(), &sub)? {
            logical_of(m, &sub)?;
        }
    }
    Ok(reified)
}

/// `ReifiedBVExpr.bitVecAtom e synthetic`.
pub fn bit_vec_atom(m: &mut LemmaM<'_>, e: &Expr, synthetic: bool) -> Res<Option<ReifiedBVExpr>> {
    let Some(width) = is_valid_bit_vec_atom(m.inner_mut(), e)? else {
        return Ok(None);
    };
    Ok(Some(register_atom(m, e, &width, synthetic)?))
}

/// `ReifiedBVPred.boolAtom e`: a Boolean atom `t` as `(BitVec.ofBool t).getLsbD 0`.
pub fn pred_bool_atom(m: &mut LemmaM<'_>, e: &Expr) -> Res<Option<ReifiedBVPred>> {
    if !is_valid_bool_atom(m.inner_mut(), e)? {
        return Ok(None);
    }
    let atom_expr = mk_bool_atom_wrapper(sym(m.inner_mut()), e)?;
    let atom = register_atom(m, &atom_expr, &Nat::small(1), false)?;
    let bv_pred = BVPred::get_lsb_d(Nat::small(1), atom.bv_expr().clone(), Nat::small(0));
    let expr = share(
        m.inner_mut(),
        app(
            c(BVPRED_GETLSBD.get()),
            &[&nat_u(1), atom.expr(), &nat_u(0)],
        ),
    )?;
    let (a2, e2) = (atom.clone(), e.clone());
    let proof = proof_closure(move |m| {
        let atom_eval = bv_expr_mk_eval_expr(m, a2.width(), a2.expr())?;
        let atom_proof =
            bv_expr_evals_at_atoms(m, &a2)?.unwrap_or_else(|| mk_bv_refl(a2.width(), &atom_eval));
        Ok(Some(app(
            c(STD_TACTIC_BVDECIDE_REFLECT_BITVEC_OFBOOL_CONGR.get()),
            &[&e2, &atom_eval, &atom_proof],
        )))
    });
    Ok(Some(ReifiedBVPred::mk(bv_pred, e.clone(), proof, expr)))
}

/// `ReifiedBVLogical.boolAtom t`.
pub fn logical_bool_atom(m: &mut LemmaM<'_>, t: &Expr) -> Res<Option<ReifiedBVLogical>> {
    let Some(pred) = pred_bool_atom(m, t)? else {
        return Ok(None);
    };
    Ok(Some(of_pred(m.inner_mut(), &pred)?))
}

/// `ReifiedBVExpr.of origExpr`: reify a bitvector term, or abstract it as an atom.
pub fn bv_expr_of(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVExpr>> {
    expr_go_or_atom(m, orig_expr)
}

/// `ReifiedBVExpr.of.goOrAtom origExpr`.
fn expr_go_or_atom(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVExpr>> {
    with_bv_expr_cache(m, orig_expr, |m, e| match expr_go(m, e)? {
        Some(r) => Ok(Some(r)),
        None => bit_vec_atom(m, e, false),
    })
}

/// `ReifiedBVExpr.of.binaryCongrProof lhs rhs lhsExpr rhsExpr congrThm`.
fn binary_congr_proof(
    m: &mut ReifyM<'_>,
    lhs: &ReifiedBVExpr,
    rhs: &ReifiedBVExpr,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    congr_thm: &Expr,
) -> Res<Option<Expr>> {
    let lhs_eval = bv_expr_mk_eval_expr(m, lhs.width(), lhs.expr())?;
    let rhs_eval = bv_expr_mk_eval_expr(m, rhs.width(), rhs.expr())?;
    let lp = bv_expr_evals_at_atoms(m, lhs)?;
    let rp = bv_expr_evals_at_atoms(m, rhs)?;
    let w = lhs.width().clone();
    let Some((lp, rp)) = simplify_binary_proof(|e| mk_bv_refl(&w, e), &lhs_eval, lp, &rhs_eval, rp)
    else {
        return Ok(None);
    };
    Ok(Some(app(
        congr_thm.clone(),
        &[lhs_expr, rhs_expr, &lhs_eval, &rhs_eval, &lp, &rp],
    )))
}

/// `ReifiedBVExpr.of.unaryCongrProof inner innerExpr congrProof`.
fn unary_congr_proof(
    m: &mut ReifyM<'_>,
    inner: &ReifiedBVExpr,
    inner_expr: &Expr,
    congr_proof: &Expr,
) -> Res<Option<Expr>> {
    let inner_eval = bv_expr_mk_eval_expr(m, inner.width(), inner.expr())?;
    let Some(inner_proof) = bv_expr_evals_at_atoms(m, inner)? else {
        return Ok(None);
    };
    Ok(Some(app(
        congr_proof.clone(),
        &[&nat(inner.width()), inner_expr, &inner_eval, &inner_proof],
    )))
}

/// `ReifiedBVExpr.of.binaryReflection lhsExpr rhsExpr op congrThm origExpr`.
fn binary_reflection(
    m: &mut LemmaM<'_>,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    op: BVBinOp,
    congr_thm: &Name,
    orig_expr: &Expr,
) -> Res<Option<ReifiedBVExpr>> {
    let Some(lhs) = expr_go_or_atom(m, lhs_expr)? else {
        return Ok(None);
    };
    let Some(rhs) = expr_go_or_atom(m, rhs_expr)? else {
        return Ok(None);
    };
    if rhs.width() != lhs.width() {
        return Ok(None);
    }
    let bv_expr = BVExpr::bin(
        lhs.width().clone(),
        lhs.bv_expr().clone(),
        op,
        rhs.bv_expr().clone(),
    );
    let expr = share(
        m.inner_mut(),
        app(
            c(BVEXPR_BIN.get()),
            &[
                &nat(lhs.width()),
                lhs.expr(),
                &super::basic::to_expr_bv_bin_op(op),
                rhs.expr(),
            ],
        ),
    )?;
    let congr = Expr::app(c(congr_thm), nat(lhs.width()));
    let (l2, r2, le2, re2) = (lhs.clone(), rhs.clone(), lhs_expr.clone(), rhs_expr.clone());
    let proof = proof_closure(move |m| binary_congr_proof(m, &l2, &r2, &le2, &re2, &congr));
    Ok(Some(ReifiedBVExpr::mk(
        lhs.width().clone(),
        bv_expr,
        orig_expr.clone(),
        proof,
        expr,
    )))
}

/// `ReifiedBVExpr.of.unaryReflection innerExpr op congrThm origExpr`.
fn unary_reflection(
    m: &mut LemmaM<'_>,
    inner_expr: &Expr,
    op: BVUnOp,
    congr_thm: &Name,
    orig_expr: &Expr,
) -> Res<Option<ReifiedBVExpr>> {
    let Some(inner) = expr_go_or_atom(m, inner_expr)? else {
        return Ok(None);
    };
    let expr = share(
        m.inner_mut(),
        app(
            c(BVEXPR_UN.get()),
            &[
                &nat(inner.width()),
                &super::basic::to_expr_bv_un_op(&op),
                inner.expr(),
            ],
        ),
    )?;
    let bv_expr = BVExpr::un(inner.width().clone(), op, inner.bv_expr().clone());
    let congr = c(congr_thm);
    let (i2, ie2) = (inner.clone(), inner_expr.clone());
    let proof = proof_closure(move |m| unary_congr_proof(m, &i2, &ie2, &congr));
    Ok(Some(ReifiedBVExpr::mk(
        inner.width().clone(),
        bv_expr,
        orig_expr.clone(),
        proof,
        expr,
    )))
}

/// `ReifiedBVExpr.of.shiftConstLikeReflection distance innerExpr shiftOp shiftOpName congrThm origExpr`.
fn shift_const_like_reflection(
    m: &mut LemmaM<'_>,
    distance: &Nat,
    inner_expr: &Expr,
    shift_op: fn(Nat) -> BVUnOp,
    shift_op_name: &Name,
    congr_thm: &Name,
    orig_expr: &Expr,
) -> Res<Option<ReifiedBVExpr>> {
    let Some(inner) = expr_go_or_atom(m, inner_expr)? else {
        return Ok(None);
    };
    let bv_expr = BVExpr::un(
        inner.width().clone(),
        shift_op(distance.clone()),
        inner.bv_expr().clone(),
    );
    let expr = share(
        m.inner_mut(),
        app(
            c(BVEXPR_UN.get()),
            &[
                &nat(inner.width()),
                &Expr::app(c(shift_op_name), nat(distance)),
                inner.expr(),
            ],
        ),
    )?;
    let congr = Expr::app(c(congr_thm), nat(distance));
    let (i2, ie2) = (inner.clone(), inner_expr.clone());
    let proof = proof_closure(move |m| unary_congr_proof(m, &i2, &ie2, &congr));
    Ok(Some(ReifiedBVExpr::mk(
        inner.width().clone(),
        bv_expr,
        orig_expr.clone(),
        proof,
        expr,
    )))
}

/// `ReifiedBVExpr.of.shiftReflection distanceExpr innerExpr shiftOp shiftOpName congrThm origExpr`.
fn shift_reflection(
    m: &mut LemmaM<'_>,
    distance_expr: &Expr,
    inner_expr: &Expr,
    shift_op: fn(Nat, Nat, BVExpr, BVExpr) -> BVExpr,
    shift_op_name: &Name,
    congr_thm: &Name,
    orig_expr: &Expr,
) -> Res<Option<ReifiedBVExpr>> {
    let Some(inner) = expr_go_or_atom(m, inner_expr)? else {
        return Ok(None);
    };
    let Some(distance) = expr_go_or_atom(m, distance_expr)? else {
        return Ok(None);
    };
    let bv_expr = shift_op(
        inner.width().clone(),
        distance.width().clone(),
        inner.bv_expr().clone(),
        distance.bv_expr().clone(),
    );
    let expr = share(
        m.inner_mut(),
        app(
            c(shift_op_name),
            &[
                &nat(inner.width()),
                &nat(distance.width()),
                inner.expr(),
                distance.expr(),
            ],
        ),
    )?;
    let congr = app(c(congr_thm), &[&nat(inner.width()), &nat(distance.width())]);
    let (i2, d2, ie2, de2) = (
        inner.clone(),
        distance.clone(),
        inner_expr.clone(),
        distance_expr.clone(),
    );
    let proof = proof_closure(move |m| binary_congr_proof(m, &i2, &d2, &ie2, &de2, &congr));
    Ok(Some(ReifiedBVExpr::mk(
        inner.width().clone(),
        bv_expr,
        orig_expr.clone(),
        proof,
        expr,
    )))
}

/// The shift arms' common head: `distance? ← getNatOrBvValue? β distanceExpr`, the
/// constant-shift error, and `β` a bitvector type.
fn shift_arm(
    m: &mut LemmaM<'_>,
    a: &[Expr],
    shift_op: fn(Nat, Nat, BVExpr, BVExpr) -> BVExpr,
    shift_op_name: &Name,
    congr_thm: &Name,
    orig_expr: &Expr,
) -> Res<Option<ReifiedBVExpr>> {
    let (alpha, beta, inner_expr, distance_expr) = (&a[0], &a[1], &a[4], &a[5]);
    let distance = get_nat_or_bv_value_q(m.inner_mut(), beta, distance_expr);
    let Some(w) = le(alpha, BITVEC.get(), 1) else {
        return Ok(None);
    };
    if crate::sym::lit_values::is_nat_value(&w[0]) && distance.is_some() {
        let msg = crate::core::rt::message::of_str(
            "internal error: constant shift should have been eliminated.",
        );
        return crate::meta::imports::throw_error_meta(m.meta_m_mut(), msg);
    }
    if le(beta, BITVEC.get(), 1).is_none() {
        return Ok(None);
    }
    shift_reflection(
        m,
        distance_expr,
        inner_expr,
        shift_op,
        shift_op_name,
        congr_thm,
        orig_expr,
    )
}

/// `ReifiedBVExpr.of.go origExpr`.
fn expr_go(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVExpr>> {
    check_system(m)?;
    let t = match_discr(m, orig_expr);
    let bin: [(&Name, BVBinOp, &Name); 6] = [
        (
            P_HAND.get(),
            BVBinOp::And,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_AND_CONGR.get(),
        ),
        (
            P_HXOR.get(),
            BVBinOp::Xor,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_XOR_CONGR.get(),
        ),
        (
            P_HADD.get(),
            BVBinOp::Add,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ADD_CONGR.get(),
        ),
        (
            P_HMUL.get(),
            BVBinOp::Mul,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_MUL_CONGR.get(),
        ),
        (
            P_HDIV.get(),
            BVBinOp::Udiv,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_UDIV_CONGR.get(),
        ),
        (
            P_HMOD.get(),
            BVBinOp::Umod,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_UMOD_CONGR.get(),
        ),
    ];
    if le(&t, P_BITVEC_OF_NAT.get(), 2).is_some() {
        return go_bv_lit(m, orig_expr);
    }
    for (head, op, congr) in bin {
        if let Some(a) = le(&t, head, 6) {
            return binary_reflection(m, &a[4], &a[5], op, congr, orig_expr);
        }
    }
    if let Some(a) = le(&t, P_COMPLEMENT.get(), 3) {
        return unary_reflection(
            m,
            &a[2],
            BVUnOp::not(),
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_NOT_CONGR.get(),
            orig_expr,
        );
    }
    if let Some(a) = le(&t, P_HSHIFT_LEFT.get(), 6) {
        return shift_arm(
            m,
            &a,
            BVExpr::shift_left,
            BVEXPR_SHIFTLEFT.get(),
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_SHIFTLEFT_CONGR.get(),
            orig_expr,
        );
    }
    if let Some(a) = le(&t, P_HSHIFT_RIGHT.get(), 6) {
        return shift_arm(
            m,
            &a,
            BVExpr::shift_right,
            BVEXPR_SHIFTRIGHT.get(),
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_SHIFTRIGHT_CONGR.get(),
            orig_expr,
        );
    }
    if let Some(a) = le(&t, P_SSHIFT_RIGHT.get(), 3) {
        let Some(distance) = get_nat_value(&a[2]) else {
            return Ok(None);
        };
        return shift_const_like_reflection(
            m,
            &distance,
            &a[1],
            BVUnOp::arith_shift_right_const,
            BVUNOP_ARITHSHIFTRIGHTCONST.get(),
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ARITHSHIFTRIGHTNAT_CONGR.get(),
            orig_expr,
        );
    }
    if let Some(a) = le(&t, P_SSHIFT_RIGHT_Q.get(), 4) {
        return shift_reflection(
            m,
            &a[3],
            &a[2],
            BVExpr::arith_shift_right,
            BVEXPR_ARITHSHIFTRIGHT.get(),
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ARITHSHIFTRIGHT_CONGR.get(),
            orig_expr,
        );
    }
    if let Some(a) = le(&t, P_HAPPEND.get(), 6) {
        let (lhs_expr, rhs_expr) = (&a[4], &a[5]);
        let Some(lhs) = expr_go_or_atom(m, lhs_expr)? else {
            return Ok(None);
        };
        let Some(rhs) = expr_go_or_atom(m, rhs_expr)? else {
            return Ok(None);
        };
        let w = lhs.width().add(rhs.width());
        let bv_expr = BVExpr::append(
            lhs.width().clone(),
            rhs.width().clone(),
            w.clone(),
            lhs.bv_expr().clone(),
            rhs.bv_expr().clone(),
        );
        let w_expr = nat(&w);
        let refl = crate::meta::app_builder::exports::mk_eq_refl(m.meta_m_mut(), w_expr.clone())?;
        let expr = share(
            m.inner_mut(),
            app(
                c(BVEXPR_APPEND.get()),
                &[
                    &nat(lhs.width()),
                    &nat(rhs.width()),
                    &w_expr,
                    lhs.expr(),
                    rhs.expr(),
                    &refl,
                ],
            ),
        )?;
        let (l2, r2, le2, re2) = (lhs.clone(), rhs.clone(), lhs_expr.clone(), rhs_expr.clone());
        let proof = proof_closure(move |m| {
            let lhs_eval = bv_expr_mk_eval_expr(m, l2.width(), l2.expr())?;
            let rhs_eval = bv_expr_mk_eval_expr(m, r2.width(), r2.expr())?;
            let lp = bv_expr_evals_at_atoms(m, &l2)?;
            let rp = bv_expr_evals_at_atoms(m, &r2)?;
            let (lw, rw) = (l2.width().clone(), r2.width().clone());
            let Some((lp, rp)) = simplify_binary_proof_q(
                |e| mk_bv_refl(&lw, e),
                &lhs_eval,
                lp,
                |e| mk_bv_refl(&rw, e),
                &rhs_eval,
                rp,
            ) else {
                return Ok(None);
            };
            Ok(Some(app(
                c(STD_TACTIC_BVDECIDE_REFLECT_BITVEC_APPEND_CONGR.get()),
                &[
                    &nat(l2.width()),
                    &nat(r2.width()),
                    &le2,
                    &lhs_eval,
                    &re2,
                    &rhs_eval,
                    &lp,
                    &rp,
                ],
            )))
        });
        return Ok(Some(ReifiedBVExpr::mk(
            w,
            bv_expr,
            orig_expr.clone(),
            proof,
            expr,
        )));
    }
    if let Some(a) = le(&t, P_REPLICATE.get(), 3) {
        let (n_expr, inner_expr) = (&a[1], &a[2]);
        let Some(inner) = expr_go_or_atom(m, inner_expr)? else {
            return Ok(None);
        };
        let Some(n) = get_nat_value(n_expr) else {
            return Ok(None);
        };
        let new_w = inner.width().mul(&n);
        let bv_expr = BVExpr::replicate(
            inner.width().clone(),
            new_w.clone(),
            n.clone(),
            inner.bv_expr().clone(),
        );
        let new_w_expr = nat(&new_w);
        let refl =
            crate::meta::app_builder::exports::mk_eq_refl(m.meta_m_mut(), new_w_expr.clone())?;
        let expr = share(
            m.inner_mut(),
            app(
                c(BVEXPR_REPLICATE.get()),
                &[
                    &nat(inner.width()),
                    &new_w_expr,
                    &nat(&n),
                    inner.expr(),
                    &refl,
                ],
            ),
        )?;
        let (i2, ie2, n2) = (inner.clone(), inner_expr.clone(), n.clone());
        let proof = proof_closure(move |m| {
            let inner_eval = bv_expr_mk_eval_expr(m, i2.width(), i2.expr())?;
            let Some(inner_proof) = bv_expr_evals_at_atoms(m, &i2)? else {
                return Ok(None);
            };
            Ok(Some(app(
                c(STD_TACTIC_BVDECIDE_REFLECT_BITVEC_REPLICATE_CONGR.get()),
                &[&nat(&n2), &nat(i2.width()), &ie2, &inner_eval, &inner_proof],
            )))
        });
        return Ok(Some(ReifiedBVExpr::mk(
            new_w,
            bv_expr,
            orig_expr.clone(),
            proof,
            expr,
        )));
    }
    if let Some(a) = le(&t, P_EXTRACT_LSB_Q.get(), 4) {
        let (start_expr, len_expr, inner_expr) = (&a[1], &a[2], &a[3]);
        let Some(start) = get_nat_value(start_expr) else {
            return Ok(None);
        };
        let Some(len) = get_nat_value(len_expr) else {
            return Ok(None);
        };
        let Some(inner) = expr_go_or_atom(m, inner_expr)? else {
            return Ok(None);
        };
        let bv_expr = BVExpr::extract(
            inner.width().clone(),
            start,
            len.clone(),
            inner.bv_expr().clone(),
        );
        let expr = share(
            m.inner_mut(),
            app(
                c(BVEXPR_EXTRACT.get()),
                &[&nat(inner.width()), start_expr, len_expr, inner.expr()],
            ),
        )?;
        let (i2, ie2, se2, lne2) = (
            inner.clone(),
            inner_expr.clone(),
            start_expr.clone(),
            len_expr.clone(),
        );
        let proof = proof_closure(move |m| {
            let inner_eval = bv_expr_mk_eval_expr(m, i2.width(), i2.expr())?;
            let Some(inner_proof) = bv_expr_evals_at_atoms(m, &i2)? else {
                return Ok(None);
            };
            Ok(Some(app(
                c(STD_TACTIC_BVDECIDE_REFLECT_BITVEC_EXTRACT_CONGR.get()),
                &[
                    &se2,
                    &lne2,
                    &nat(i2.width()),
                    &ie2,
                    &inner_eval,
                    &inner_proof,
                ],
            )))
        });
        return Ok(Some(ReifiedBVExpr::mk(
            len,
            bv_expr,
            orig_expr.clone(),
            proof,
            expr,
        )));
    }
    let rotates: [(&Name, fn(Nat) -> BVUnOp, &Name, &Name); 2] = [
        (
            P_ROTATE_LEFT.get(),
            BVUnOp::rotate_left,
            BVUNOP_ROTATELEFT.get(),
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ROTATELEFT_CONGR.get(),
        ),
        (
            P_ROTATE_RIGHT.get(),
            BVUnOp::rotate_right,
            BVUNOP_ROTATERIGHT.get(),
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_ROTATERIGHT_CONGR.get(),
        ),
    ];
    for (head, op, op_name, congr) in rotates {
        if let Some(a) = le(&t, head, 3) {
            // rotateReflection
            let Some(distance) = get_nat_value(&a[2]) else {
                return Ok(None);
            };
            return shift_const_like_reflection(m, &distance, &a[1], op, op_name, congr, orig_expr);
        }
    }
    if let Some(a) = le(&t, P_COND.get(), 4) {
        let (discr_expr, lhs_expr, rhs_expr) = (&a[1], &a[2], &a[3]);
        let Some(atom) = bit_vec_atom(m, orig_expr, true)? else {
            return Ok(None);
        };
        let Some(discr) = logical_of(m, discr_expr)? else {
            return Ok(None);
        };
        let Some(lhs) = expr_go_or_atom(m, lhs_expr)? else {
            return Ok(None);
        };
        let Some(rhs) = expr_go_or_atom(m, rhs_expr)? else {
            return Ok(None);
        };
        add_cond_lemmas(
            m, &discr, &atom, &lhs, &rhs, discr_expr, orig_expr, lhs_expr, rhs_expr,
        )?;
        return Ok(Some(atom));
    }
    let unaries: [(&Name, fn() -> BVUnOp, &Name); 3] = [
        (
            P_REVERSE.get(),
            BVUnOp::reverse,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_REVERSE_CONGR.get(),
        ),
        (
            P_CLZ.get(),
            BVUnOp::clz,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_CLZ_CONGR.get(),
        ),
        (
            P_CPOP.get(),
            BVUnOp::cpop,
            STD_TACTIC_BVDECIDE_REFLECT_BITVEC_CPOP_CONGR.get(),
        ),
    ];
    for (head, op, congr) in unaries {
        if let Some(a) = le(&t, head, 2) {
            return unary_reflection(m, &a[1], op(), congr, orig_expr);
        }
    }
    Ok(None)
}

/// `ReifiedBVExpr.of.goBvLit x`.
fn go_bv_lit(m: &mut LemmaM<'_>, x: &Expr) -> Res<Option<ReifiedBVExpr>> {
    let Some(v) = get_bitvec_value(x) else {
        return bit_vec_atom(m, x, false);
    };
    Ok(Some(mk_bv_const(m.inner_mut(), v.n(), v.val())?))
}

/// `ReifiedBVPred.of origExpr`.
pub fn pred_of(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVPred>> {
    with_bv_pred_cache(m, orig_expr, |m, e| match pred_go(m, e)? {
        Some(p) => Ok(Some(p)),
        None => pred_bool_atom(m, e),
    })
}

/// `ReifiedBVPred.of.go origExpr`.
fn pred_go(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVPred>> {
    let t = match_discr(m, orig_expr);
    if let Some(a) = le(&t, BEQ_BEQ.get(), 4) {
        if le(&a[0], BITVEC.get(), 1).is_none() {
            return Ok(None);
        }
        return pred_binary_reflection(m, &a[2], &a[3], BVBinPred::Eq, orig_expr);
    }
    if let Some(a) = le(&t, P_ULT.get(), 3) {
        return pred_binary_reflection(m, &a[1], &a[2], BVBinPred::Ult, orig_expr);
    }
    if let Some(a) = le(&t, P_GET_LSBD.get(), 3) {
        let (sub_expr, idx_expr) = (&a[1], &a[2]);
        let Some(sub) = bv_expr_of(m, sub_expr)? else {
            return Ok(None);
        };
        let Some(idx) = get_nat_value(idx_expr) else {
            return Ok(None);
        };
        return Ok(Some(mk_get_lsb_d(
            m.inner_mut(),
            &sub,
            sub_expr,
            &idx,
            orig_expr,
        )?));
    }
    Ok(None)
}

/// `ReifiedBVPred.of.binaryReflection lhsExpr rhsExpr pred origExpr`.
fn pred_binary_reflection(
    m: &mut LemmaM<'_>,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    pred: BVBinPred,
    orig_expr: &Expr,
) -> Res<Option<ReifiedBVPred>> {
    let Some(lhs) = bv_expr_of(m, lhs_expr)? else {
        return Ok(None);
    };
    let Some(rhs) = bv_expr_of(m, rhs_expr)? else {
        return Ok(None);
    };
    mk_bin_pred(
        m.inner_mut(),
        &lhs,
        &rhs,
        lhs_expr,
        rhs_expr,
        pred,
        orig_expr,
    )
}

/// `ReifiedBVLogical.of origExpr`.
pub fn logical_of(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVLogical>> {
    logical_go_or_atom(m, orig_expr)
}

/// `ReifiedBVLogical.of.goOrAtom origExpr`.
fn logical_go_or_atom(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVLogical>> {
    with_bv_logical_cache(m, orig_expr, |m, e| match logical_go(m, e)? {
        Some(b) => Ok(Some(b)),
        None => logical_bool_atom(m, e),
    })
}

/// `ReifiedBVLogical.of.go origExpr`.
fn logical_go(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVLogical>> {
    check_system(m)?;
    let t = match_discr(m, orig_expr);
    if le(&t, BOOL_TRUE.get(), 0).is_some() {
        return Ok(Some(mk_bool_const(m.inner_mut(), true)?));
    }
    if le(&t, P_BOOL_FALSE.get(), 0).is_some() {
        return Ok(Some(mk_bool_const(m.inner_mut(), false)?));
    }
    if let Some(a) = le(&t, BOOL_NOT.get(), 1) {
        let sub_expr = &a[0];
        let Some(sub) = logical_go_or_atom(m, sub_expr)? else {
            return Ok(None);
        };
        return Ok(Some(mk_not(m.inner_mut(), &sub, sub_expr, orig_expr)?));
    }
    if let Some(a) = le(&t, P_BOOL_AND.get(), 2) {
        return gate_reflection(m, &a[0], &a[1], Gate::And, orig_expr);
    }
    if let Some(a) = le(&t, P_BOOL_XOR.get(), 2) {
        return gate_reflection(m, &a[0], &a[1], Gate::Xor, orig_expr);
    }
    if let Some(a) = le(&t, BEQ_BEQ.get(), 4) {
        let alpha = match_discr(m, &a[0]);
        if le(&alpha, BOOL.get(), 0).is_some() {
            return gate_reflection(m, &a[2], &a[3], Gate::Beq, orig_expr);
        }
        if le(&alpha, BITVEC.get(), 1).is_some() {
            return go_pred(m, orig_expr);
        }
        return Ok(None);
    }
    if let Some(a) = le(&t, P_COND.get(), 4) {
        let (discr_expr, lhs_expr, rhs_expr) = (&a[1], &a[2], &a[3]);
        let Some(discr) = logical_go_or_atom(m, discr_expr)? else {
            return Ok(None);
        };
        let Some(lhs) = logical_go_or_atom(m, lhs_expr)? else {
            return Ok(None);
        };
        let Some(rhs) = logical_go_or_atom(m, rhs_expr)? else {
            return Ok(None);
        };
        return Ok(Some(mk_ite(
            m.inner_mut(),
            &discr,
            &lhs,
            &rhs,
            discr_expr,
            lhs_expr,
            rhs_expr,
            orig_expr,
        )?));
    }
    go_pred(m, orig_expr)
}

/// `ReifiedBVLogical.of.gateReflection lhsExpr rhsExpr gate origExpr`.
fn gate_reflection(
    m: &mut LemmaM<'_>,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
    gate: Gate,
    orig_expr: &Expr,
) -> Res<Option<ReifiedBVLogical>> {
    let Some(lhs) = logical_go_or_atom(m, lhs_expr)? else {
        return Ok(None);
    };
    let Some(rhs) = logical_go_or_atom(m, rhs_expr)? else {
        return Ok(None);
    };
    Ok(Some(mk_gate(
        m.inner_mut(),
        &lhs,
        &rhs,
        lhs_expr,
        rhs_expr,
        gate,
        orig_expr,
    )?))
}

/// `ReifiedBVLogical.of.goPred origExpr`.
fn go_pred(m: &mut LemmaM<'_>, orig_expr: &Expr) -> Res<Option<ReifiedBVLogical>> {
    let Some(pred) = pred_of(m, orig_expr)? else {
        return Ok(None);
    };
    Ok(Some(of_pred(m.inner_mut(), &pred)?))
}

// ----- C entries (the compiled signatures' argument forms)

fn lopt<T: Value>(v: Option<T>) -> lean_types::Option<T> {
    match v {
        Some(v) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// `ReifiedBVExpr.evalsAtAtoms reified`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.evalsAtAtoms", boxed)]
pub fn entry_bv_expr_evals_at_atoms(
    m: &mut ReifyM<'_>,
    r: ReifiedBVExpr,
) -> Res<lean_types::Option<Expr>> {
    Ok(lopt(bv_expr_evals_at_atoms(m, &r)?))
}

/// `ReifiedBVPred.evalsAtAtoms reified`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVPred.evalsAtAtoms", boxed)]
pub fn entry_bv_pred_evals_at_atoms(
    m: &mut ReifyM<'_>,
    r: ReifiedBVPred,
) -> Res<lean_types::Option<Expr>> {
    Ok(lopt(bv_pred_evals_at_atoms(m, &r)?))
}

/// `ReifiedBVLogical.evalsAtAtoms reified`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.evalsAtAtoms", boxed)]
pub fn entry_bv_logical_evals_at_atoms(
    m: &mut ReifyM<'_>,
    r: ReifiedBVLogical,
) -> Res<lean_types::Option<Expr>> {
    Ok(lopt(bv_logical_evals_at_atoms(m, &r)?))
}

/// `isValidBitVecAtom e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.isValidBitVecAtom", boxed, red_arg(x0, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_is_valid_bit_vec_atom(m: &mut ReifyM<'_>, e: Expr) -> Res<lean_types::Option<Nat>> {
    Ok(lopt(is_valid_bit_vec_atom(m, &e)?))
}

/// `isValidBoolAtom e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.isValidBoolAtom", boxed, red_arg(x0, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_is_valid_bool_atom(m: &mut ReifyM<'_>, e: Expr) -> Res<bool> {
    is_valid_bool_atom(m, &e)
}

/// `ReifiedBVExpr.bitVecAtom e synthetic`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.bitVecAtom", boxed)]
pub fn entry_bit_vec_atom(
    m: &mut LemmaM<'_>,
    e: Expr,
    synthetic: bool,
) -> Res<lean_types::Option<ReifiedBVExpr>> {
    Ok(lopt(bit_vec_atom(m, &e, synthetic)?))
}

/// `ReifiedBVExpr.of origExpr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.of", boxed)]
pub fn entry_bv_expr_of(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<ReifiedBVExpr>> {
    Ok(lopt(bv_expr_of(m, &e)?))
}

/// `ReifiedBVLogical.boolAtom t`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.boolAtom", boxed)]
pub fn entry_logical_bool_atom(
    m: &mut LemmaM<'_>,
    t: Expr,
) -> Res<lean_types::Option<ReifiedBVLogical>> {
    Ok(lopt(logical_bool_atom(m, &t)?))
}

/// `ReifiedBVLogical.of origExpr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.of", boxed)]
pub fn entry_logical_of(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<ReifiedBVLogical>> {
    Ok(lopt(logical_of(m, &e)?))
}

/// `ReifiedBVPred.boolAtom e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVPred.boolAtom", boxed)]
pub fn entry_pred_bool_atom(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<ReifiedBVPred>> {
    Ok(lopt(pred_bool_atom(m, &e)?))
}

/// `ReifiedBVPred.of origExpr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVPred.of", boxed)]
pub fn entry_pred_of(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<ReifiedBVPred>> {
    Ok(lopt(pred_of(m, &e)?))
}

/// `ReifiedBVExpr.getNatOrBvValue? ty expr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.getNatOrBvValue?", boxed, red_arg(x0, x1 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_nat_or_bv_value_q(
    m: &mut ReifyM<'_>,
    ty: Expr,
    expr: &Expr,
) -> Res<lean_types::Option<Nat>> {
    Ok(lopt(get_nat_or_bv_value_q(m, &ty, expr)))
}

/// `ReifiedBVExpr.mkBVConst val` (`val : BitVec w`).
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.mkBVConst", boxed, red_arg(x0, x1, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_mk_bv_const(
    m: &mut ReifyM<'_>,
    w: Nat,
    val: lean_types::init::prelude::BitVec,
) -> Res<ReifiedBVExpr> {
    mk_bv_const(m, &w, &val)
}

/// `ReifiedBVExpr.mkBVRefl w expr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.mkBVRefl")]
pub fn entry_mk_bv_refl(w: Nat, expr: Expr) -> Expr {
    mk_bv_refl(&w, &expr)
}

/// `ReifiedBVExpr.mkEvalExpr w expr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.mkEvalExpr", boxed)]
pub fn entry_bv_expr_mk_eval_expr(m: &mut ReifyM<'_>, w: Nat, expr: Expr) -> Res<Expr> {
    bv_expr_mk_eval_expr(m, &w, &expr)
}

/// `ReifiedBVPred.mkBinPred lhs rhs lhsExpr rhsExpr pred origExpr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVPred.mkBinPred", boxed, red_arg(x0, x1, x2, x3, x4, x5, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, void), red_arg_boxed, repr(x4 = u8))]
pub fn entry_mk_bin_pred(
    m: &mut ReifyM<'_>,
    lhs: ReifiedBVExpr,
    rhs: ReifiedBVExpr,
    lhs_expr: Expr,
    rhs_expr: Expr,
    pred: BVBinPred,
    orig_expr: Expr,
) -> Res<lean_types::Option<ReifiedBVPred>> {
    Ok(lopt(mk_bin_pred(
        m, &lhs, &rhs, &lhs_expr, &rhs_expr, pred, &orig_expr,
    )?))
}

/// `ReifiedBVPred.mkGetLsbD sub subExpr idx origExpr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVPred.mkGetLsbD", boxed, red_arg(x0, x1, x2, x3, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)]
pub fn entry_mk_get_lsb_d(
    m: &mut ReifyM<'_>,
    sub: ReifiedBVExpr,
    sub_expr: Expr,
    idx: Nat,
    orig_expr: Expr,
) -> Res<ReifiedBVPred> {
    mk_get_lsb_d(m, &sub, &sub_expr, &idx, &orig_expr)
}

/// `ReifiedBVLogical.mkBoolConst val`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.mkBoolConst", boxed, red_arg(x0, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_mk_bool_const(m: &mut ReifyM<'_>, val: bool) -> Res<ReifiedBVLogical> {
    mk_bool_const(m, val)
}

/// `ReifiedBVLogical.mkEvalExpr expr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.mkEvalExpr", boxed)]
pub fn entry_logical_mk_eval_expr(m: &mut ReifyM<'_>, expr: Expr) -> Res<Expr> {
    logical_mk_eval_expr(m, &expr)
}

/// `ReifiedBVLogical.mkGate lhs rhs lhsExpr rhsExpr gate origExpr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.mkGate", boxed, red_arg(x0, x1, x2, x3, x4, x5, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, void), red_arg_boxed, repr(x4 = u8))]
pub fn entry_mk_gate(
    m: &mut ReifyM<'_>,
    lhs: ReifiedBVLogical,
    rhs: ReifiedBVLogical,
    lhs_expr: Expr,
    rhs_expr: Expr,
    gate: Gate,
    orig_expr: Expr,
) -> Res<ReifiedBVLogical> {
    mk_gate(m, &lhs, &rhs, &lhs_expr, &rhs_expr, gate, &orig_expr)
}

/// `ReifiedBVLogical.mkIte discr lhs rhs discrExpr lhsExpr rhsExpr origExpr`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.mkIte", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, x17 borrowed, void), red_arg_boxed)]
pub fn entry_mk_ite(
    m: &mut ReifyM<'_>,
    discr: ReifiedBVLogical,
    lhs: ReifiedBVLogical,
    rhs: ReifiedBVLogical,
    discr_expr: Expr,
    lhs_expr: Expr,
    rhs_expr: Expr,
    orig_expr: Expr,
) -> Res<ReifiedBVLogical> {
    mk_ite(
        m,
        &discr,
        &lhs,
        &rhs,
        &discr_expr,
        &lhs_expr,
        &rhs_expr,
        &orig_expr,
    )
}

/// `ReifiedBVLogical.mkNot sub subExpr origExpr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.mkNot", boxed, red_arg(x0, x1, x2, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn entry_mk_not(
    m: &mut ReifyM<'_>,
    sub: ReifiedBVLogical,
    sub_expr: Expr,
    orig_expr: Expr,
) -> Res<ReifiedBVLogical> {
    mk_not(m, &sub, &sub_expr, &orig_expr)
}

/// `ReifiedBVLogical.mkRefl expr`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.mkRefl")]
pub fn entry_logical_mk_refl(expr: Expr) -> Expr {
    logical_mk_refl(&expr)
}

/// `ReifiedBVLogical.mkTrans x y z hxy hyz`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.mkTrans")]
pub fn entry_logical_mk_trans(x: Expr, y: Expr, z: Expr, hxy: Expr, hyz: Expr) -> Expr {
    logical_mk_trans(&x, &y, &z, &hxy, &hyz)
}

/// `ReifiedBVLogical.ofPred bvPred`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.ofPred", boxed, red_arg(x0, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_of_pred(m: &mut ReifyM<'_>, p: ReifiedBVPred) -> Res<ReifiedBVLogical> {
    of_pred(m, &p)
}

/// `addCondLemmas discr atom lhs rhs discrExpr atomExpr lhsExpr rhsExpr`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.addCondLemmas", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x7, x8 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, x17 borrowed, x18 borrowed, x19 borrowed, void), red_arg_boxed)]
pub fn entry_add_cond_lemmas(
    m: &mut LemmaM<'_>,
    discr: ReifiedBVLogical,
    atom: ReifiedBVExpr,
    lhs: ReifiedBVExpr,
    rhs: ReifiedBVExpr,
    discr_expr: Expr,
    atom_expr: Expr,
    lhs_expr: Expr,
    rhs_expr: Expr,
) -> Res<()> {
    add_cond_lemmas(
        m,
        &discr,
        &atom,
        &lhs,
        &rhs,
        &discr_expr,
        &atom_expr,
        &lhs_expr,
        &rhs_expr,
    )
}

/// `addCondLemmas.mkCondTrueLemma discr atom lhs discrExpr atomExpr lhsExpr rhsExpr`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Reflect.ReifiedLemmas.0.Lean.Meta.Tactic.BVDecide.addCondLemmas.mkCondTrueLemma", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, x17 borrowed, void), red_arg_boxed)]
pub fn entry_mk_cond_true_lemma(
    m: &mut ReifyM<'_>,
    discr: ReifiedBVLogical,
    atom: ReifiedBVExpr,
    lhs: ReifiedBVExpr,
    discr_expr: Expr,
    atom_expr: Expr,
    lhs_expr: Expr,
    rhs_expr: Expr,
) -> Res<lean_types::Option<SatAtBVLogical>> {
    Ok(lopt(mk_cond_lemma(
        m,
        &discr,
        &atom,
        &lhs,
        &discr_expr,
        &atom_expr,
        &lhs_expr,
        &rhs_expr,
        true,
    )?))
}

/// `addCondLemmas.mkCondFalseLemma discr atom rhs discrExpr atomExpr lhsExpr rhsExpr`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Reflect.ReifiedLemmas.0.Lean.Meta.Tactic.BVDecide.addCondLemmas.mkCondFalseLemma", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, x17 borrowed, void), red_arg_boxed)]
pub fn entry_mk_cond_false_lemma(
    m: &mut ReifyM<'_>,
    discr: ReifiedBVLogical,
    atom: ReifiedBVExpr,
    rhs: ReifiedBVExpr,
    discr_expr: Expr,
    atom_expr: Expr,
    lhs_expr: Expr,
    rhs_expr: Expr,
) -> Res<lean_types::Option<SatAtBVLogical>> {
    Ok(lopt(mk_cond_lemma(
        m,
        &discr,
        &atom,
        &rhs,
        &discr_expr,
        &atom_expr,
        &lhs_expr,
        &rhs_expr,
        false,
    )?))
}

/// `SatAtBVLogical.and x y`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.SatAtBVLogical.and", boxed, red_arg(x0, x1, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_sat_and(
    m: &mut ReifyM<'_>,
    x: SatAtBVLogical,
    y: SatAtBVLogical,
) -> Res<SatAtBVLogical> {
    sat_and(m, &x, &y)
}

/// `SatAtBVLogical.of hyp`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.SatAtBVLogical.of", boxed)]
pub fn entry_sat_of(m: &mut LemmaM<'_>, hyp: Hyp) -> Res<lean_types::Option<SatAtBVLogical>> {
    Ok(lopt(sat_of(m, &hyp)?))
}

/// `SatAtBVLogical.proveFalse x h`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.SatAtBVLogical.proveFalse", boxed)]
pub fn entry_prove_false(m: &mut ReifyM<'_>, x: SatAtBVLogical, h: Expr) -> Res<Expr> {
    prove_false(m, &x, &h)
}

/// `registerAtom e width synthetic`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.registerAtom",
    boxed
)]
pub fn entry_register_atom(
    m: &mut LemmaM<'_>,
    e: Expr,
    width: Nat,
    synthetic: bool,
) -> Res<ReifiedBVExpr> {
    register_atom(m, &e, &width, synthetic)
}

/// `ReifiedBVExpr.of.binaryCongrProof lhs rhs lhsExpr rhsExpr congrThm`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.of.binaryCongrProof",
    boxed
)]
pub fn entry_binary_congr_proof(
    m: &mut ReifyM<'_>,
    lhs: ReifiedBVExpr,
    rhs: ReifiedBVExpr,
    lhs_expr: Expr,
    rhs_expr: Expr,
    congr_thm: Expr,
) -> Res<lean_types::Option<Expr>> {
    Ok(lopt(binary_congr_proof(
        m, &lhs, &rhs, &lhs_expr, &rhs_expr, &congr_thm,
    )?))
}

/// `ReifiedBVExpr.of.binaryReflection lhsExpr rhsExpr op congrThm origExpr`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.of.binaryReflection", boxed, repr(x2 = u8))]
pub fn entry_binary_reflection(
    m: &mut LemmaM<'_>,
    lhs_expr: Expr,
    rhs_expr: Expr,
    op: BVBinOp,
    congr_thm: Name,
    orig_expr: Expr,
) -> Res<lean_types::Option<ReifiedBVExpr>> {
    Ok(lopt(binary_reflection(
        m, &lhs_expr, &rhs_expr, op, &congr_thm, &orig_expr,
    )?))
}

/// `ReifiedBVExpr.of.go origExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.of.go",
    boxed
)]
pub fn entry_expr_go(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<ReifiedBVExpr>> {
    Ok(lopt(expr_go(m, &e)?))
}

/// `ReifiedBVExpr.of.goBvLit x`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.of.goBvLit",
    boxed
)]
pub fn entry_go_bv_lit(m: &mut LemmaM<'_>, x: Expr) -> Res<lean_types::Option<ReifiedBVExpr>> {
    Ok(lopt(go_bv_lit(m, &x)?))
}

/// `ReifiedBVExpr.of.goOrAtom origExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.of.goOrAtom",
    boxed
)]
pub fn entry_expr_go_or_atom(
    m: &mut LemmaM<'_>,
    e: Expr,
) -> Res<lean_types::Option<ReifiedBVExpr>> {
    Ok(lopt(expr_go_or_atom(m, &e)?))
}

/// `ReifiedBVExpr.of.unaryCongrProof inner innerExpr congrProof`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.of.unaryCongrProof",
    boxed
)]
pub fn entry_unary_congr_proof(
    m: &mut ReifyM<'_>,
    inner: ReifiedBVExpr,
    inner_expr: Expr,
    congr_proof: Expr,
) -> Res<lean_types::Option<Expr>> {
    Ok(lopt(unary_congr_proof(
        m,
        &inner,
        &inner_expr,
        &congr_proof,
    )?))
}

/// `ReifiedBVExpr.of.unaryReflection innerExpr op congrThm origExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVExpr.of.unaryReflection",
    boxed
)]
pub fn entry_unary_reflection(
    m: &mut LemmaM<'_>,
    inner_expr: Expr,
    op: BVUnOp,
    congr_thm: Name,
    orig_expr: Expr,
) -> Res<lean_types::Option<ReifiedBVExpr>> {
    Ok(lopt(unary_reflection(
        m,
        &inner_expr,
        op,
        &congr_thm,
        &orig_expr,
    )?))
}

/// `ReifiedBVLogical.of.gateReflection lhsExpr rhsExpr gate origExpr`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.of.gateReflection", boxed, repr(x2 = u8))]
pub fn entry_gate_reflection(
    m: &mut LemmaM<'_>,
    lhs_expr: Expr,
    rhs_expr: Expr,
    gate: Gate,
    orig_expr: Expr,
) -> Res<lean_types::Option<ReifiedBVLogical>> {
    Ok(lopt(gate_reflection(
        m, &lhs_expr, &rhs_expr, gate, &orig_expr,
    )?))
}

/// `ReifiedBVLogical.of.go origExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.of.go",
    boxed
)]
pub fn entry_logical_go(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<ReifiedBVLogical>> {
    Ok(lopt(logical_go(m, &e)?))
}

/// `ReifiedBVLogical.of.goOrAtom origExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.of.goOrAtom",
    boxed
)]
pub fn entry_logical_go_or_atom(
    m: &mut LemmaM<'_>,
    e: Expr,
) -> Res<lean_types::Option<ReifiedBVLogical>> {
    Ok(lopt(logical_go_or_atom(m, &e)?))
}

/// `ReifiedBVLogical.of.goPred origExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVLogical.of.goPred",
    boxed
)]
pub fn entry_go_pred(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<ReifiedBVLogical>> {
    Ok(lopt(go_pred(m, &e)?))
}

/// `ReifiedBVPred.of.binaryReflection lhsExpr rhsExpr pred origExpr`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVPred.of.binaryReflection", boxed, repr(x2 = u8))]
pub fn entry_pred_binary_reflection(
    m: &mut LemmaM<'_>,
    lhs_expr: Expr,
    rhs_expr: Expr,
    pred: BVBinPred,
    orig_expr: Expr,
) -> Res<lean_types::Option<ReifiedBVPred>> {
    Ok(lopt(pred_binary_reflection(
        m, &lhs_expr, &rhs_expr, pred, &orig_expr,
    )?))
}

/// `ReifiedBVPred.of.go origExpr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.ReifiedBVPred.of.go",
    boxed
)]
pub fn entry_pred_go(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<ReifiedBVPred>> {
    Ok(lopt(pred_go(m, &e)?))
}

// ----- Reify.lean: uninterpreted function atoms

use lean_types::lean::message::MessageData;

/// `checkFunAtom.unwrapBoolAtom e`: the argument of a `BitVec.ofBool` wrapper, and whether there
/// was one.
fn unwrap_bool_atom(m: &mut ReifyM<'_>, e: &Expr) -> (Expr, bool) {
    let e2 = crate::meta::offset::instantiate_mvars_if_mvar_app(super::basic::reify_meta(m), e);
    let e2 = crate::data::vocab::expr2::cleanup_annotations(e2);
    if let ExprView::App { arg, .. } = e2.view() {
        // `e.appFnCleanup`: the function of the (cleaned-up) application itself.
        let f = crate::data::vocab::expr::app_fn_cleanup(e2.clone());
        if crate::data::vocab::expr::is_const_of(&f, BITVEC_OF_BOOL.get()) {
            return (arg.clone(), true);
        }
    }
    (e.clone(), false)
}

/// `checkFunAtom.getCongrMask fn args`: which arguments congruence may rewrite, when `fn` has
/// first-order congruence information.
fn get_congr_mask(m: &mut ReifyM<'_>, f: &Expr, args: &[Expr]) -> Res<Option<Vec<bool>>> {
    use lean_types::lean::meta::sym::sym_m::CongrInfoView;
    let info = crate::sym::simp::congr_info::get_congr_info(sym(m), f.clone())?;
    let size = |n: &Nat| n.to_u64().map_or(usize::MAX, |n| n as usize);
    Ok(match info.view() {
        CongrInfoView::None | CongrInfoView::CongrTheorem { .. } => None,
        CongrInfoView::FixedPrefix {
            prefix_size,
            suffix_size,
        } => {
            let (p, s) = (size(prefix_size), size(suffix_size));
            let mut mask = vec![false; p];
            mask.extend(std::iter::repeat_n(true, s));
            mask.extend(std::iter::repeat_n(
                false,
                args.len().saturating_sub(s).saturating_sub(p),
            ));
            Some(mask)
        }
        CongrInfoView::Interlaced { rewritable } => {
            let mut mask: Vec<bool> = rewritable.iter().map(|b| b.view()).collect();
            let extra = args.len().saturating_sub(mask.len());
            mask.extend(std::iter::repeat_n(false, extra));
            Some(mask)
        }
        CongrInfoView::_Phantom(n, _) => match n {},
    })
}

/// `withLocalDeclsDND decls k` at `MetaM`: one anonymous default local per type, in order.
fn with_local_decls_dnd<R>(
    m: &mut lean_types::monad::MetaM<'_>,
    types: &[Expr],
    acc: &mut Vec<Expr>,
    k: &mut dyn FnMut(&mut lean_types::monad::MetaM<'_>, &[Expr]) -> Res<R>,
) -> Res<R> {
    if acc.len() < types.len() {
        let ty = types[acc.len()].clone();
        crate::meta::scoped::with_local_decl_imp(
            m,
            Name::anonymous(),
            lean_types::lean::expr::BinderInfo::Default,
            ty,
            0,
            |m, x| {
                acc.push(x);
                let r = with_local_decls_dnd(m, types, acc, k);
                acc.pop();
                r
            },
        )
    } else {
        let xs = acc.clone();
        k(m, &xs)
    }
}

/// `checkFunAtom.getFunctionPattern funAtom mask`: `fun xs => fn args` with the masked arguments
/// abstracted.
fn get_function_pattern(m: &mut ReifyM<'_>, fun_atom: &Expr, mask: &[bool]) -> Res<Expr> {
    let f = crate::data::vocab::expr::get_app_fn(fun_atom);
    let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(fun_atom.clone())
        .iter()
        .cloned()
        .collect();
    if args.len() != mask.len() {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &lean_obj::LString::new("Lean.Meta.Tactic.BVDecide.Reflect.Reify"),
            &lean_obj::LString::new(
                "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.checkFunAtom.getFunctionPattern",
            ),
            Nat::small(92),
            Nat::small(6),
            &lean_obj::LString::new("assertion violation: args.size == mask.size\n      "),
        );
        let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
        let _ = slean_init::core_data::init::prelude::panic(&none, msg);
    }
    let mut decls = Vec::new();
    for (arg, mk) in args.iter().zip(mask.iter()) {
        if *mk {
            decls.push(crate::sym::infer_type::infer_type(sym(m), arg.clone())?);
        }
    }
    let pattern = {
        let mut k = |meta: &mut lean_types::monad::MetaM<'_>, vars: &[Expr]| -> Res<Expr> {
            let mut new_args = Vec::with_capacity(args.len());
            let mut seen = 0;
            for (arg, mk) in args.iter().zip(mask.iter()) {
                if *mk {
                    new_args.push(vars[seen].clone());
                    seen += 1;
                } else {
                    new_args.push(arg.clone());
                }
            }
            let expr = crate::data::vocab::expr::mk_app_n(f.clone(), &LArray::from_vec(new_args));
            crate::meta::binding::mk_lambda_fvars(
                meta,
                &LArray::from_vec(vars.to_vec()),
                expr,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        };
        with_local_decls_dnd(super::basic::reify_meta(m), &decls, &mut Vec::new(), &mut k)?
    };
    share(m, pattern)
}

/// `checkFunAtom e`: with `+uf`, a function application over interpreted arguments registered as
/// a function atom (its pattern and congruence mask kept for the CEGAR UF solver); its masked
/// arguments, to reify as atoms themselves.
pub fn check_fun_atom(m: &mut LemmaM<'_>, e: &Expr) -> Res<Option<Vec<Expr>>> {
    check_fun_atom_ge_4_36(m, e)
}

fn check_fun_atom_ge_4_36(m: &mut LemmaM<'_>, e: &Expr) -> Res<Option<Vec<Expr>>> {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
        ContextApi, FunAtom, FunAtomApi, FunStateApi, TheoryStateApi,
    };
    use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
    if !m.inner_mut().ctx().config().uf() {
        return Ok(None);
    }
    let (e, is_bool_atom) = unwrap_bool_atom(m.inner_mut(), e);
    {
        let e = e.clone();
        crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), move || {
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new("Checking for fun atom "),
                ),
                crate::data::vocab::message_format::of_expr_port(e),
            )
        })?;
    }
    let f = crate::data::vocab::expr::get_app_fn(&e);
    let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(e.clone())
        .iter()
        .cloned()
        .collect();
    if args.is_empty() {
        return Ok(None);
    }
    let mut interpreted = Vec::with_capacity(args.len());
    for arg in &args {
        let b = is_valid_bit_vec_atom(m.inner_mut(), arg)?.is_some()
            || is_valid_bool_atom(m.inner_mut(), arg)?;
        interpreted.push(b);
    }
    if interpreted.iter().all(|b| !*b) {
        return Ok(None);
    }
    let Some(congr_mask) = get_congr_mask(m.inner_mut(), &f, &args)? else {
        return Ok(None);
    };
    let interpreted: Vec<bool> = interpreted
        .iter()
        .zip(congr_mask.iter())
        .map(|(l, r)| *l && *r)
        .collect();
    if interpreted.iter().all(|b| !*b) {
        return Ok(None);
    }
    let fun_pattern = get_function_pattern(m.inner_mut(), &e, &interpreted)?;
    let mask = LArray::from_vec(
        interpreted
            .iter()
            .map(|b| lean_types::Boxed::new(*b))
            .collect(),
    );
    {
        let (e, mask, pattern) = (e.clone(), mask.clone(), fun_pattern.clone());
        super::basic::modify_theory_state(m.inner_mut(), move |ts| {
            let fs = ts.fun_state().clone();
            let atoms = fs.atoms().clone().push(FunAtom::mk(e, is_bool_atom));
            let masks = fs.masks().clone().push(mask);
            let patterns = fs.patterns().clone().push(pattern);
            ts.with_fun_state(
                fs.with_atoms(atoms)
                    .with_masks(masks)
                    .with_patterns(patterns),
            )
        });
    }
    {
        let (e, mask) = (e.clone(), interpreted.clone());
        crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), move || {
            let items: Vec<MessageData> = mask
                .iter()
                .map(|b| {
                    crate::core::rt::message::of_text_string(lean_obj::LString::new(if *b {
                        "true"
                    } else {
                        "false"
                    }))
                })
                .collect();
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        crate::data::vocab::message_format::string_to_message_data_port(
                            lean_obj::LString::new("Registered fun atom: "),
                        ),
                        crate::data::vocab::message_format::of_expr_port(e),
                    ),
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new(", mask: "),
                    ),
                ),
                crate::data::vocab::message::message_of_list(lean_types::List::from_vec(items)),
            )
        })?;
    }
    Ok(Some(
        args.iter()
            .zip(interpreted.iter())
            .filter(|(_, b)| **b)
            .map(|(a, _)| a.clone())
            .collect(),
    ))
}

/// `checkFunAtom e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Reflect.Reify.0.Lean.Meta.Tactic.BVDecide.checkFunAtom",
    boxed
)]
pub fn entry_check_fun_atom(m: &mut LemmaM<'_>, e: Expr) -> Res<lean_types::Option<LArray<Expr>>> {
    Ok(match check_fun_atom(m, &e)? {
        Some(subs) => lean_types::Option::some(LArray::from_vec(subs)),
        None => lean_types::Option::none(),
    })
}
