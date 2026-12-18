//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/AC.lean` (Copyright (c) 2025
//! Lean FRO, LLC, Apache 2.0; authors Henrik Böving, Alex Keizer, Siddharth Bhat): `bv_ac_nf`,
//! which canonicalizes both sides of an `=` or `==` over an associative-commutative operator
//! (bitvector multiplication) so that the factors they share come first, proved by `ac_rfl`, as
//! `Simp.main`'s `post` over each hypothesis the pass has not normalized yet.
//!
//! `VarStateM := StateT VarState MetaM` passes its state by value: its functions take the state
//! after their own arguments and return it beside their value (the compiled `_ × VarState` pair).
//! The lambdas the compiler lifted out of `canonicalizeWithSharing` and the passes keep their
//! entries; some take the closed terms and constant-folded values their compiled callers pass
//! (`_lam_4`'s `true` and `false`, the trace class), which their Rust bodies build themselves.

use crate::core::rt::message::{MessageData, indent_expr, of_expr, of_str, of_text};
use crate::core::rt::trace::{
    MetaStack as _, default_trace_result, is_tracing_enabled_for, trace, with_trace_node,
};
use crate::data::vocab::expr::{mk_app2, mk_app4, mk_nat_lit};
use crate::meta::basic::MetaOps as _;
use crate::meta::expr_match::safe::{SpineRef, app_args};
use crate::sym::bv_decide::normalize::basic;
use lean_obj::closure::Closure;
use lean_obj::statics::LeanLazy;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::bv_decide::normalize::ac::{Op, SharedCoefficients, VarState};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass;
use lean_types::lean::meta::tactic::simp::types::{Methods, Result as SimpResult, Step};
use lean_types::lean::meta::transform::TransformStep;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{MetaM, MetaSimpM, PreProcessM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::HashMapExt as _;

type Res<T> = Result<T, Exception>;

/// `CoefficientsMap := Std.HashMap VarIndex Nat`.
type CoefficientsMap = HashMap<Nat, Nat>;

crate::static_name! {
    N_BITVEC = "BitVec";
    N_BITVEC_INST_MUL = "BitVec.instMul";
    N_INST_HMUL = "instHMul";
    N_BITVEC_OF_NAT = "BitVec.ofNat";
    N_HMUL_HMUL = "HMul.hMul";
    N_BEQ_BEQ = "BEq.beq";
    N_EQ = "Eq";
    C_META_TACTIC_BV = "Meta.Tactic.bv";
}

fn levels(ls: Vec<Level>) -> List<Level> {
    List::from_vec(ls)
}

// ---- Closed terms (spec 002 FR16): built once, the objects every call returns.

/// `.const ``BitVec []`.
static BITVEC_CONST: LeanLazy<Expr> =
    LeanLazy::new(|| Expr::r#const(N_BITVEC.get().clone(), List::nil()));
/// `.const ``BitVec.instMul []`.
static BITVEC_INST_MUL_CONST: LeanLazy<Expr> =
    LeanLazy::new(|| Expr::r#const(N_BITVEC_INST_MUL.get().clone(), List::nil()));
/// `mkConst ``instHMul [Level.zero]`.
static INST_HMUL_CONST: LeanLazy<Expr> =
    LeanLazy::new(|| Expr::r#const(N_INST_HMUL.get().clone(), levels(vec![Level::zero()])));
/// `mkConst ``BitVec.ofNat []`.
static BITVEC_OF_NAT_CONST: LeanLazy<Expr> =
    LeanLazy::new(|| Expr::r#const(N_BITVEC_OF_NAT.get().clone(), List::nil()));
/// `mkConst ``HMul.hMul [0, 0, 0]`.
static HMUL_CONST: LeanLazy<Expr> = LeanLazy::new(|| {
    Expr::r#const(
        N_HMUL_HMUL.get().clone(),
        levels(vec![Level::zero(), Level::zero(), Level::zero()]),
    )
});

/// `.continue` (`Simp.Step.continue none`).
static STEP_CONTINUE: LeanLazy<Step> =
    LeanLazy::new(|| Step::r#continue(lean_types::Option::none()));

static MSG_FOUND_BINARY_OP: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str("Found binary operation '"));
static MSG_SPACE: LeanLazy<MessageData> = LeanLazy::new(|| of_str(" "));
static MSG_EXPECTED: LeanLazy<MessageData> = LeanLazy::new(|| of_str("', expected '"));
static MSG_TREATING_AS_ATOM: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str("'.Treating as atom."));
static MSG_INDEX: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str("internal error (this is a bug!): index "));
static MSG_OUT_OF_RANGE: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str(" out of range, the current state only has "));
static MSG_VARIABLES: LeanLazy<MessageData> = LeanLazy::new(|| of_str(" variables:\n\n"));
static MSG_CANONICALIZE_WITH_SHARING: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str("canonicalizeWithSharing"));
static MSG_CANONICALIZING: LeanLazy<MessageData> = LeanLazy::new(|| of_str("Canonicalizing: "));
static MSG_FAILED_TO_RECOGNIZE: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str("Failed to recognize operation: "));
static MSG_MISMATCH_LHS: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str("Operations mismatch:\n      the left-hand-side has operation "));
static MSG_NEWLINE_INDENT: LeanLazy<MessageData> = LeanLazy::new(|| of_str("\n        "));
static MSG_MISMATCH_RHS: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str("\n      but the right-hand-side has operation "));
static MSG_WITH_RESPECT_TO: LeanLazy<MessageData> =
    LeanLazy::new(|| of_str("Canonicalizing with respect to operation: '"));
static MSG_QUOTE_DOT: LeanLazy<MessageData> = LeanLazy::new(|| of_str("'."));
/// `m!"bv_ac_nf {checkEmoji}"`, the prefix of both `found` messages.
static MSG_BV_AC_NF_CHECK: LeanLazy<MessageData> = LeanLazy::new(|| {
    MessageData::compose(
        of_str("bv_ac_nf "),
        of_str(
            crate::lean_globals::lean::util::trace::CHECK_EMOJI
                .get()
                .as_str(),
        ),
    )
});
/// `m!"bv_ac_nf {checkEmoji} found `BEq.beq`."`.
static MSG_FOUND_BEQ: LeanLazy<MessageData> = LeanLazy::new(|| {
    MessageData::compose(
        MSG_BV_AC_NF_CHECK.get().clone(),
        of_str(" found `BEq.beq`."),
    )
});
/// `m!"bv_ac_nf {checkEmoji} found `Eq`."`.
static MSG_FOUND_EQ: LeanLazy<MessageData> = LeanLazy::new(|| {
    MessageData::compose(MSG_BV_AC_NF_CHECK.get().clone(), of_str(" found `Eq`."))
});

fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

// ---- Expr helpers

/// `BitVec.mkType w`: `mkApp (.const ``BitVec []) w`.
pub fn bit_vec_mk_type(w: Expr) -> Expr {
    Expr::app(BITVEC_CONST.get().clone(), w)
}

/// `BitVec.mkInstMul w`: `mkApp (.const ``BitVec.instMul []) w`.
pub fn bit_vec_mk_inst_mul(w: Expr) -> Expr {
    Expr::app(BITVEC_INST_MUL_CONST.get().clone(), w)
}

/// `BitVec.mkInstHMul w`: `mkApp2 (mkConst ``instHMul [Level.zero]) (BitVec.mkType w)
/// (mkInstMul w)`.
pub fn bit_vec_mk_inst_hmul(w: Expr) -> Expr {
    mk_app2(
        INST_HMUL_CONST.get().clone(),
        bit_vec_mk_type(w.clone()),
        bit_vec_mk_inst_mul(w),
    )
}

/// `mkBitVecLit w n`: the literal `BitVec.ofNat w n`.
pub fn mk_bit_vec_lit(w: Expr, n: Nat) -> Expr {
    mk_app2(BITVEC_OF_NAT_CONST.get().clone(), w, mk_nat_lit(n))
}

// ---- Op

/// `Op.ofExpr? e`: `.mul w` when `e` is `HMul.hMul (BitVec w) _ _ _` (a term-level
/// `match_expr`: no instantiation).
pub fn op_of_expr_q(e: &Expr) -> Option<Op> {
    let args = app_args(e, N_HMUL_HMUL.get(), 4)?;
    let w = app_args(&args[0], N_BITVEC.get(), 1)?;
    Some(Op::mk(w[0].clone()))
}

/// `Op.ofApp2? e`: the operation of an application `op x y`.
pub fn op_of_app2_q(e: &Expr) -> Option<Op> {
    let ExprView::App { r#fn, .. } = e.view() else {
        return None;
    };
    let ExprView::App { r#fn: op, .. } = r#fn.view() else {
        return None;
    };
    op_of_expr_q(op)
}

/// `Op.toExpr op`: `@HMul.hMul (BitVec w) (BitVec w) (BitVec w) (BitVec.mkInstHMul w)`.
pub fn op_to_expr(op: &Op) -> Expr {
    let w = op.w().clone();
    let bv = bit_vec_mk_type(w.clone());
    let inst = bit_vec_mk_inst_hmul(w);
    mk_app4(HMUL_CONST.get().clone(), bv.clone(), bv.clone(), bv, inst)
}

/// `Op.neutralElement op`: `mkBitVecLit w 1`.
pub fn op_neutral_element(op: &Op) -> Expr {
    mk_bit_vec_lit(op.w().clone(), Nat::small(1))
}

/// `Op.isSameKind op op'`: whether `op'` parses as an operation of `op`'s kind (every operation
/// is a multiplication; the widths are not compared).
pub fn op_is_same_kind(_op: &Op, op2: &Expr) -> bool {
    op_of_expr_q(op2).is_some()
}

/// `instance : ToMessageData Op`'s function: `m!"{toExpr op}"`.
pub fn op_to_message_data(op: &Op) -> MessageData {
    of_expr(&op_to_expr(op))
}

// ---- VarStateM

/// `VarStateM.run' x s`: `x`'s value from the state `s`.
pub fn var_state_m_run_prime<T>(
    m: &mut MetaM<'_>,
    s: VarState,
    x: impl FnOnce(&mut MetaM<'_>, VarState) -> Res<(T, VarState)>,
) -> Res<T> {
    Ok(x(m, s)?.0)
}

/// `VarStateM.exprToVar e`: the index of the atom `e`, the next free one (recorded) when `e` is
/// new.
pub fn var_state_m_expr_to_var(e: Expr, s: VarState) -> (Nat, VarState) {
    if let Some(idx) = s.expr_to_var_index().get(&e) {
        return (idx.clone(), s);
    }
    let next_index = Nat::small(s.expr_to_var_index().size());
    let s = s
        .update_expr_to_var_index(|m| m.insert(e.clone(), next_index.clone()))
        .update_var_to_expr(|a| a.push(e));
    (next_index, s)
}

/// `VarStateM.varToExpr idx`: the atom of the index `idx`.
pub fn var_state_m_var_to_expr(m: &mut MetaM<'_>, idx: &Nat, s: VarState) -> Res<(Expr, VarState)> {
    let var_to_expr = s.var_to_expr().clone();
    if let Some(e) = idx.to_u64().and_then(|i| var_to_expr.get(i as usize)) {
        return Ok((e.clone(), s));
    }
    let atoms: Vec<MessageData> = var_to_expr.iter().map(of_expr).collect();
    let msg = compose(MSG_INDEX.get().clone(), of_text(&idx.to_string()));
    let msg = compose(msg, MSG_OUT_OF_RANGE.get().clone());
    let msg = compose(msg, of_text(&var_to_expr.len().to_string()));
    let msg = compose(msg, MSG_VARIABLES.get().clone());
    let msg = compose(
        msg,
        crate::core::rt::message::of_list(List::from_vec(atoms)),
    );
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `VarStateM.computeCoefficients op e`: how many times each atom occurs in `e`, a tree of `op`
/// applications whose leaves are the atoms (any other term).
pub fn var_state_m_compute_coefficients(
    m: &mut MetaM<'_>,
    op: &Op,
    e: Expr,
    s: VarState,
) -> Res<(CoefficientsMap, VarState)> {
    compute_coefficients_go(m, op, HashMap::empty(), e, s)
}

/// `VarStateM.computeCoefficients.incrVar coeff e`: `e`'s count one higher.
fn compute_coefficients_incr_var(
    coeff: CoefficientsMap,
    e: Expr,
    s: VarState,
) -> (CoefficientsMap, VarState) {
    let (idx, s) = var_state_m_expr_to_var(e, s);
    // `coeff.alter idx (fun c => some <| (c.getD 0) + 1)`
    let c = coeff
        .get(&idx)
        .cloned()
        .unwrap_or_else(|| Nat::small(0))
        .add(&Nat::small(1));
    (coeff.insert(idx, c), s)
}

/// `VarStateM.computeCoefficients.go coeff e`.
fn compute_coefficients_go(
    m: &mut MetaM<'_>,
    op: &Op,
    coeff: CoefficientsMap,
    e: Expr,
    s: VarState,
) -> Res<(CoefficientsMap, VarState)> {
    // `e@(AC.bin op' x y)`: `.app (.app op' x) y`.
    if let ExprView::App { r#fn, arg: y } = e.view()
        && let ExprView::App { r#fn: op2, arg: x } = r#fn.view()
    {
        if op_is_same_kind(op, op2) {
            let (coeff, s) = compute_coefficients_go(m, op, coeff, x.clone(), s)?;
            return compute_coefficients_go(m, op, coeff, y.clone(), s);
        }
        trace(m, C_META_TACTIC_BV.get(), || {
            let msg = compose(MSG_FOUND_BINARY_OP.get().clone(), of_expr(op2));
            let msg = compose(msg, MSG_SPACE.get().clone());
            let msg = compose(msg, of_expr(x));
            let msg = compose(msg, MSG_SPACE.get().clone());
            let msg = compose(msg, of_expr(y));
            let msg = compose(msg, MSG_EXPECTED.get().clone());
            let msg = compose(msg, op_to_message_data(op));
            compose(msg, MSG_TREATING_AS_ATOM.get().clone())
        })?;
        return Ok(compute_coefficients_incr_var(coeff, e, s));
    }
    Ok(compute_coefficients_incr_var(coeff, e, s))
}

/// `x.modify idx (fun cnt => cnt - commonCnt)`, `idx` one of `x`'s keys.
fn coefficients_sub(x: CoefficientsMap, idx: &Nat, common_cnt: &Nat) -> CoefficientsMap {
    match x.get(idx).cloned() {
        Some(cnt) => x.insert(idx.clone(), cnt.sub(common_cnt)),
        None => x,
    }
}

/// `SharedCoefficients.compute x y`: the counts `x` and `y` share, and what is left of each.
pub fn shared_coefficients_compute(x: CoefficientsMap, y: CoefficientsMap) -> SharedCoefficients {
    let swapped_xy = x.size() > y.size();
    let (x, y) = if swapped_xy { (y, x) } else { (x, y) };
    // O(|x|) = O(min(|x|, |y|)): the smaller map is folded.
    let common: CoefficientsMap = x.fold(HashMap::empty(), |common, idx, x_cnt| match y.get(idx) {
        Some(y_cnt) => {
            let min = if x_cnt <= y_cnt { x_cnt } else { y_cnt };
            common.insert(idx.clone(), min.clone())
        }
        None => common,
    });
    let x = common.fold(x, |x, idx, common_cnt| coefficients_sub(x, idx, common_cnt));
    let y = common.fold(y, |y, idx, common_cnt| coefficients_sub(y, idx, common_cnt));
    let (x, y) = if swapped_xy { (y, x) } else { (x, y) };
    SharedCoefficients::mk(common, x, y)
}

/// `vars[i]!` on the state's atoms: Lean's out-of-bounds panic, then `default`.
fn var_to_expr_bang(s: &VarState, var: &Nat) -> Expr {
    match var.to_u64().and_then(|i| s.var_to_expr().get(i as usize)) {
        Some(e) => e.clone(),
        None => crate::compiler_ir::array_get_bang_out_of_bounds(
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .default()
                .clone(),
        ),
    }
}

/// `CoefficientsMap.toExpr coeff op`: the product of the atoms, each as many times as its count,
/// in the order of their indices; `none` when every count is zero.
pub fn coefficients_map_to_expr(coeff: &CoefficientsMap, op: &Op, s: &VarState) -> Option<Expr> {
    // A sorted array of the indices gives the canonical order: O(|coeff| log |coeff|).
    let coeff_arr: Vec<(Nat, Nat)> = coeff.fold(Vec::new(), |mut v, idx, cnt| {
        v.push((idx.clone(), cnt.clone()));
        v
    });
    let coeff_arr = crate::tactic::calls::lean_qsort(coeff_arr, |a, b| a.0 < b.0);
    let mut acc: Option<Expr> = None;
    for (var, cnt) in &coeff_arr {
        let expr = var_to_expr_bang(s, var);
        let mut i = Nat::small(0);
        while i < *cnt {
            acc = Some(match acc {
                None => expr.clone(),
                Some(acc) => mk_app2(op_to_expr(op), acc, expr.clone()),
            });
            i = i.add(&Nat::small(1));
        }
    }
    acc
}

/// `proveEqualityByAC x y`: a proof of `x = y`, the two sides equal up to associativity and
/// commutativity, by `ac_rfl`.
pub fn prove_equality_by_ac(m: &mut MetaM<'_>, x: Expr, y: Expr) -> Res<Expr> {
    let expected_type = crate::meta::app_builder::mk_eq(m, x, y)?;
    let proof = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(expected_type),
        lean_types::lean::metavar_context::MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let goal = crate::data::vocab::expr::mvar_id_bang(&proof);
    crate::tactic::meta::tactic::ac::rewrite_unnormalized_refl(m, &goal)?;
    Ok(m.instantiate_mvars(proof))
}

// ---- canonicalizeWithSharing

/// `canonicalizeWithSharing P lhs rhs`: `P lhs rhs` rewritten to `P (common ⊕ lhs')
/// (common ⊕ rhs')` when both sides apply the same recognized operation, under a
/// `canonicalizeWithSharing` trace node; `.continue` otherwise.
pub fn canonicalize_with_sharing(
    m: &mut MetaSimpM<'_>,
    p: Expr,
    lhs: Expr,
    rhs: Expr,
) -> Res<Step> {
    with_trace_node(
        m,
        C_META_TACTIC_BV.get(),
        default_trace_result,
        |m, _| canonicalize_with_sharing_lam_3(m),
        |m| {
            trace(m, C_META_TACTIC_BV.get(), || {
                compose(
                    MSG_CANONICALIZING.get().clone(),
                    indent_expr(&mk_app2(p.clone(), lhs.clone(), rhs.clone())),
                )
            })?;
            canonicalize_with_sharing_k(m, p, lhs, rhs)
        },
        false,
        "",
    )
}

/// `canonicalizeWithSharing`'s message builder (`_lam_3`): `fun _ => pure m!"canonicalizeWithSharing"`.
fn canonicalize_with_sharing_lam_3(_m: &mut MetaSimpM<'_>) -> Res<MessageData> {
    Ok(MSG_CANONICALIZE_WITH_SHARING.get().clone())
}

/// `canonicalizeWithSharing`'s body after its first trace (`_lam_4`, `_lam_8`): the operations
/// of both sides, checked equal, then `VarStateM`'s canonicalization from the state `{ op }`.
fn canonicalize_with_sharing_k(m: &mut MetaSimpM<'_>, p: Expr, lhs: Expr, rhs: Expr) -> Res<Step> {
    let Some(op) = op_of_app2_q(&lhs) else {
        trace(m, C_META_TACTIC_BV.get(), || {
            compose(MSG_FAILED_TO_RECOGNIZE.get().clone(), indent_expr(&lhs))
        })?;
        return Ok(STEP_CONTINUE.get().clone());
    };
    let Some(op2) = op_of_app2_q(&rhs) else {
        trace(m, C_META_TACTIC_BV.get(), || {
            compose(MSG_FAILED_TO_RECOGNIZE.get().clone(), indent_expr(&rhs))
        })?;
        return Ok(STEP_CONTINUE.get().clone());
    };
    // The left- and right-hand sides apply different operations: nothing to do.
    if !lean_types::derive::BEq::beq(&op, &op2) {
        trace(m, C_META_TACTIC_BV.get(), || {
            let indent = MSG_NEWLINE_INDENT.get();
            let msg = compose(MSG_MISMATCH_LHS.get().clone(), op_to_message_data(&op));
            let msg = compose(msg, indent.clone());
            let msg = compose(msg, indent_expr(&lhs));
            let msg = compose(msg, MSG_MISMATCH_RHS.get().clone());
            let msg = compose(msg, op_to_message_data(&op2));
            let msg = compose(msg, indent.clone());
            compose(msg, indent_expr(&rhs))
        })?;
        return Ok(STEP_CONTINUE.get().clone());
    }
    trace(m, C_META_TACTIC_BV.get(), || {
        compose(
            compose(MSG_WITH_RESPECT_TO.get().clone(), op_to_message_data(&op)),
            MSG_QUOTE_DOT.get().clone(),
        )
    })?;
    let s = VarState::mk(op.clone(), HashMap::empty(), LArray::new());
    var_state_m_run_prime(m.meta_m_mut(), s, |m, s| {
        canonicalize_with_sharing_lam_2(m, &op, lhs, rhs, p, true, s)
    })
}

/// `canonicalizeWithSharing`'s `VarStateM` block (`_lam_2`, `_lam_5`): both sides' coefficients
/// split into the shared ones and the rest, each rebuilt as a canonical product, and the step to
/// `P lNew rNew` with its `ac_rfl` proof (the result's `cache` field `cache`).
fn canonicalize_with_sharing_lam_2(
    m: &mut MetaM<'_>,
    op: &Op,
    lhs: Expr,
    rhs: Expr,
    p: Expr,
    cache: bool,
    s: VarState,
) -> Res<(Step, VarState)> {
    let (l_coeff, s) = var_state_m_compute_coefficients(m, op, lhs.clone(), s)?;
    let (r_coeff, s) = var_state_m_compute_coefficients(m, op, rhs.clone(), s)?;
    let shared = shared_coefficients_compute(l_coeff, r_coeff);
    let common_expr_q = coefficients_map_to_expr(shared.common(), op, &s);
    let l_new_q = coefficients_map_to_expr(shared.x(), op, &s);
    let r_new_q = coefficients_map_to_expr(shared.y(), op, &s);
    // `lCoeff_{old} = commonCoeff + lCoeff_{new}`, and all of `lCoeff_{old}`'s coefficients are
    // zero iff `lhs` holds only neutral elements: then `lNew` is the canonical neutral element.
    let op_expr = op_to_expr(op);
    let merge = |a: Option<Expr>, b: Option<Expr>| -> Option<Expr> {
        // `Option.merge (mkApp2 op.toExpr) a b`
        match (a, b) {
            (None, b) => b,
            (a, None) => a,
            (Some(a), Some(b)) => Some(canonicalize_with_sharing_lam_1(op_expr.clone(), a, b)),
        }
    };
    let l_new = merge(common_expr_q.clone(), l_new_q).unwrap_or_else(|| op_neutral_element(op));
    let r_new = merge(common_expr_q, r_new_q).unwrap_or_else(|| op_neutral_element(op));
    let old_expr = mk_app2(p.clone(), lhs, rhs);
    let expr = mk_app2(p, l_new, r_new);
    let proof = prove_equality_by_ac(m, old_expr, expr.clone())?;
    let r = SimpResult::mk(expr, lean_types::Option::some(proof), cache);
    Ok((Step::r#continue(lean_types::Option::some(r)), s))
}

/// `mkApp2 op.toExpr` applied (`canonicalizeWithSharing._lam_1`).
fn canonicalize_with_sharing_lam_1(f: Expr, a: Expr, b: Expr) -> Expr {
    mk_app2(f, a, b)
}

// ---- bvAcNfpost and the tactic boilerplate

/// `bvAcNfpost e`: `canonicalizeWithSharing` on both sides of a `BEq.beq` or an `Eq`.
pub fn bv_ac_nfpost(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    // `match_expr` in `do`: on `instantiateMVarsIfMVarApp e`.
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(m.meta_m_mut(), &e);
    let spine = SpineRef::of(&e);
    if let Some(a) = spine.app_of(N_BEQ_BEQ.get(), 4) {
        let (ty, inst, lhs, rhs) = (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
        trace(m, C_META_TACTIC_BV.get(), || MSG_FOUND_BEQ.get().clone())?;
        let u_lvl = crate::meta::dec_level::get_dec_level(m.meta_m_mut(), &ty)?;
        let p = mk_app2(
            Expr::r#const(N_BEQ_BEQ.get().clone(), levels(vec![u_lvl])),
            ty,
            inst,
        );
        return canonicalize_with_sharing(m, p, lhs, rhs);
    }
    if let Some(a) = spine.app_of(N_EQ.get(), 3) {
        let (ty, lhs, rhs) = (a[0].clone(), a[1].clone(), a[2].clone());
        trace(m, C_META_TACTIC_BV.get(), || MSG_FOUND_EQ.get().clone())?;
        let u_lvl = crate::meta::infer_type::get_level(m.meta_m_mut(), &ty)?;
        let p = Expr::app(Expr::r#const(N_EQ.get().clone(), levels(vec![u_lvl])), ty);
        return canonicalize_with_sharing(m, p, lhs, rhs);
    }
    Ok(STEP_CONTINUE.get().clone())
}

lean_obj::import! {
    /// `bvAcNfpost`, as `Simp.Methods`' `post`.
    pap fn bv_ac_nfpost_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfpost___boxed" / 9;
    /// `Simp.Methods`' default `pre` (`bvAcNfTarget._lam_0`).
    pap fn default_pre_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfTarget___lam__0___boxed" / 9;
    /// `Simp.Methods`' default `dpre` (`bvAcNfTarget._lam_1`).
    pap fn default_dpre_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfTarget___lam__1___boxed" / 9;
    /// `Simp.Methods`' default `dpost` (`bvAcNfTarget._lam_2`).
    pap fn default_dpost_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfTarget___lam__2___boxed" / 9;
    /// `Simp.Methods`' default `discharge?` (`bvAcNfTarget._lam_3`).
    pap fn default_discharge_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNfTarget___lam__3___boxed" / 9;
}

/// `Simp.Methods`' default `pre`, `dpre`, `dpost` and `discharge?` (closed terms).
static DEFAULT_PRE: LeanLazy<Obj> = LeanLazy::new(|| default_pre_pap().into_obj());
static DEFAULT_DPRE: LeanLazy<Obj> = LeanLazy::new(|| default_dpre_pap().into_obj());
static DEFAULT_DPOST: LeanLazy<Obj> = LeanLazy::new(|| default_dpost_pap().into_obj());
static DEFAULT_DISCHARGE: LeanLazy<Obj> = LeanLazy::new(|| default_discharge_pap().into_obj());
/// `{ post := bvAcNfpost }`.
static BV_AC_NF_METHODS: LeanLazy<Methods> = LeanLazy::new(|| {
    Methods::mk(
        DEFAULT_PRE.get().clone(),
        bv_ac_nfpost_pap().into_obj(),
        DEFAULT_DPRE.get().clone(),
        DEFAULT_DPOST.get().clone(),
        DEFAULT_DISCHARGE.get().clone(),
        true,
    )
});

/// The simp context of `bv_ac_nf`: no lemmas, the congruence theorems and `{ Simp.neutralConfig
/// with maxSteps, instances := true }`.
fn bv_ac_nf_simp_context(
    m: &mut MetaM<'_>,
    max_steps: Nat,
) -> Res<lean_types::lean::meta::tactic::simp::types::Context> {
    let congr_theorems =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let config = slean_init::lean_globals::init::meta_types::NEUTRAL_CONFIG
        .get()
        .clone()
        .with_max_steps(max_steps)
        .with_instances(true);
    Ok(crate::simp::types::mk_context(
        m,
        config,
        LArray::new(),
        congr_theorems,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    ))
}

/// `Simp.main tgt simpCtx (methods := methods)`'s result.
fn bv_ac_nf_simp(
    m: &mut MetaM<'_>,
    tgt: Expr,
    ctx: lean_types::lean::meta::tactic::simp::types::Context,
    methods: Methods,
) -> Res<SimpResult> {
    let stats = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone();
    Ok(crate::simp::main::main(m, tgt, ctx, stats, methods)?.0)
}

/// `bvAcNfTarget mvarId maxSteps`: the goal's target in `bv_ac_nf` normal form.
pub fn bv_ac_nf_target(m: &mut MetaM<'_>, mvar_id: MVarId, max_steps: Nat) -> Res<MVarId> {
    let simp_ctx = bv_ac_nf_simp_context(m, max_steps)?;
    let ty = crate::meta::tactic_util::get_type(m, &mvar_id)?;
    let tgt = m.instantiate_mvars(ty);
    let res = bv_ac_nf_simp(m, tgt.clone(), simp_ctx, BV_AC_NF_METHODS.get().clone())?;
    crate::simp::main::apply_simp_result_to_target(m, mvar_id, &tgt, &res)
}

/// `bvAcNfHypMeta goal fvarId maxSteps`: the hypothesis in `bv_ac_nf` normal form, in the goal's
/// context; `none` when that closed the goal.
pub fn bv_ac_nf_hyp_meta(
    m: &mut MetaM<'_>,
    goal: MVarId,
    fvar_id: FVarId,
    max_steps: Nat,
) -> Res<Option<MVarId>> {
    m.with_mvar_context(&goal.clone(), |m| {
        bv_ac_nf_hyp_meta_lam_4(
            m,
            max_steps,
            fvar_id,
            DEFAULT_PRE.get().clone(),
            DEFAULT_DPRE.get().clone(),
            DEFAULT_DPOST.get().clone(),
            DEFAULT_DISCHARGE.get().clone(),
            goal,
        )
    })
}

/// `bvAcNfHypMeta`'s body in the goal's context (`_lam_4`), given `Simp.Methods`' other fields.
#[allow(clippy::too_many_arguments)]
fn bv_ac_nf_hyp_meta_lam_4(
    m: &mut MetaM<'_>,
    max_steps: Nat,
    fvar_id: FVarId,
    pre: Obj,
    dpre: Obj,
    dpost: Obj,
    discharge: Obj,
    goal: MVarId,
) -> Res<Option<MVarId>> {
    let simp_ctx = bv_ac_nf_simp_context(m, max_steps)?;
    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id.clone())?;
    let tgt = m.instantiate_mvars(ty);
    let methods = Methods::mk(
        pre,
        bv_ac_nfpost_pap().into_obj(),
        dpre,
        dpost,
        discharge,
        true,
    );
    let res = bv_ac_nf_simp(m, tgt, simp_ctx, methods)?;
    let r = crate::simp::main::apply_simp_result_to_local_decl(m, goal, fvar_id, &res, false)?;
    Ok(r.map(|(_, g)| g))
}

// ---- bvAcNormalizePass

/// `bvAcNormalizePass.run' goal` (`_lam_2`): its body in the goal's context.
pub fn bv_ac_normalize_pass_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    basic::with_mvar_context(m, &goal.clone(), |m| bv_ac_normalize_pass_lam_1(m, goal))
}

/// `bvAcNormalizePass.run'`'s body (`_lam_1`): every hypothesis not yet in AC normal form
/// normalized, then every hypothesis of the new goal marked normalized.
fn bv_ac_normalize_pass_lam_1(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    let prop_hyps = crate::meta::tactic_util::get_prop_hyps(basic::meta(m))?;
    let mut hyps = Vec::with_capacity(prop_hyps.len());
    for hyp in prop_hyps {
        if !basic::check_ac_nf(m, &hyp) {
            hyps.push(hyp);
        }
    }
    let mut new_goal = goal;
    for hyp in hyps {
        let max_steps = basic::get_config(m).max_steps().clone();
        if let Some(next_goal) =
            bv_ac_nf_hyp_meta(basic::meta(m), new_goal.clone(), hyp, max_steps)?
        {
            new_goal = next_goal;
        }
    }
    basic::with_mvar_context(m, &new_goal, |m| {
        bv_ac_normalize_pass_lam_0(m, &Nat::small(0), 0)
    })?;
    Ok(Some(new_goal))
}

/// `(← getPropHyps).forM PreProcessM.acNfFinished` (`bvAcNormalizePass._lam_0`), from the
/// hypothesis `start` (`startU` as a `USize`).
fn bv_ac_normalize_pass_lam_0(m: &mut PreProcessM<'_>, start: &Nat, start_u: usize) -> Res<()> {
    let hyps = crate::meta::tactic_util::get_prop_hyps(basic::meta(m))?;
    if *start < Nat::small(hyps.len()) {
        for hyp in hyps.iter().skip(start_u) {
            basic::ac_nf_finished(m, hyp.clone());
        }
    }
    Ok(())
}

// ---- C entries (the compiled signatures' argument forms)

/// `BitVec.mkType w`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkType")]
pub fn entry_bit_vec_mk_type(w: Expr) -> Expr {
    bit_vec_mk_type(w)
}

/// `BitVec.mkInstMul w`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkInstMul")]
pub fn entry_bit_vec_mk_inst_mul(w: Expr) -> Expr {
    bit_vec_mk_inst_mul(w)
}

/// `BitVec.mkInstHMul w`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkInstHMul")]
pub fn entry_bit_vec_mk_inst_hmul(w: Expr) -> Expr {
    bit_vec_mk_inst_hmul(w)
}

/// `mkBitVecLit w n`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.mkBitVecLit")]
pub fn entry_mk_bit_vec_lit(w: Expr, n: Nat) -> Expr {
    mk_bit_vec_lit(w, n)
}

/// `Op.ofExpr? e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.ofExpr?")]
pub fn entry_op_of_expr_q(e: Expr) -> lean_types::Option<Op> {
    lean_types::Option::from_option(op_of_expr_q(&e))
}

/// `Op.ofApp2? e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.ofApp2?")]
pub fn entry_op_of_app2_q(e: Expr) -> lean_types::Option<Op> {
    lean_types::Option::from_option(op_of_app2_q(&e))
}

/// `Op.toExpr op`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.toExpr")]
pub fn entry_op_to_expr(op: Op) -> Expr {
    op_to_expr(&op)
}

/// `Op.neutralElement op`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.neutralElement")]
pub fn entry_op_neutral_element(op: Op) -> Expr {
    op_neutral_element(&op)
}

/// `Op.isSameKind op op'`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.Op.isSameKind",
    boxed,
    red_arg(x1),
    red_arg_boxed
)]
pub fn entry_op_is_same_kind(op: &Op, op2: Expr) -> bool {
    op_is_same_kind(op, &op2)
}

/// `Op.instToMessageData._lam_0 op`: `m!"{toExpr op}"`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.instToMessageData._lam_0")]
pub fn entry_op_inst_to_message_data_lam_0(op: Op) -> MessageData {
    op_to_message_data(&op)
}

lean_obj::import! {
    /// `Op.instToMessageData._lam_0`, as the instance holds it.
    pap fn op_to_message_data_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___lam__0" / 1;
}

/// `instance : ToMessageData Op`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.Op.instToMessageData",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.AC"
)]
pub fn entry_op_inst_to_message_data() -> Obj {
    op_to_message_data_pap().into_obj()
}

/// `VarStateM.run' x s`: the compiled action `x` run from `s`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.VarStateM.run'",
    erased = [0],
    boxed,
    red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void),
    red_arg_boxed
)]
pub fn entry_var_state_m_run_prime(m: &mut MetaM<'_>, x: Obj, s: VarState) -> Res<Obj> {
    var_state_m_run_prime(m, s, |m, s| {
        let r = Closure::cast_ref(&x)
            .call(m, vec![s.into_obj()])
            .map_err(Exception::from_obj)?;
        let p = Prod::<Obj, VarState>::from_obj(r);
        Ok((p.fst().clone(), p.snd().clone()))
    })
}

/// `VarStateM.exprToVar e`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.VarStateM.exprToVar",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn entry_var_state_m_expr_to_var(
    _m: &mut MetaM<'_>,
    e: Expr,
    s: VarState,
) -> Res<Prod<Nat, VarState>> {
    let (idx, s) = var_state_m_expr_to_var(e, s);
    Ok(Prod::new(idx, s))
}

/// `VarStateM.varToExpr idx`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.VarStateM.varToExpr", boxed)]
pub fn entry_var_state_m_var_to_expr(
    m: &mut MetaM<'_>,
    idx: Nat,
    s: VarState,
) -> Res<Prod<Expr, VarState>> {
    let (e, s) = var_state_m_var_to_expr(m, &idx, s)?;
    Ok(Prod::new(e, s))
}

/// `VarStateM.computeCoefficients op e`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.VarStateM.computeCoefficients",
    boxed
)]
pub fn entry_var_state_m_compute_coefficients(
    m: &mut MetaM<'_>,
    op: Op,
    e: Expr,
    s: VarState,
) -> Res<Prod<CoefficientsMap, VarState>> {
    let (coeff, s) = var_state_m_compute_coefficients(m, &op, e, s)?;
    Ok(Prod::new(coeff, s))
}

/// `VarStateM.computeCoefficients.go op coeff e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AC.0.Lean.Meta.Tactic.BVDecide.Normalize.VarStateM.computeCoefficients.go",
    boxed
)]
pub fn entry_compute_coefficients_go(
    m: &mut MetaM<'_>,
    op: Op,
    coeff: CoefficientsMap,
    e: Expr,
    s: VarState,
) -> Res<Prod<CoefficientsMap, VarState>> {
    let (coeff, s) = compute_coefficients_go(m, &op, coeff, e, s)?;
    Ok(Prod::new(coeff, s))
}

/// `VarStateM.computeCoefficients.incrVar coeff e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AC.0.Lean.Meta.Tactic.BVDecide.Normalize.VarStateM.computeCoefficients.incrVar",
    boxed,
    red_arg(x0, x1, x2, void),
    red_arg_boxed
)]
pub fn entry_compute_coefficients_incr_var(
    _m: &mut MetaM<'_>,
    coeff: CoefficientsMap,
    e: Expr,
    s: VarState,
) -> Res<Prod<CoefficientsMap, VarState>> {
    let (coeff, s) = compute_coefficients_incr_var(coeff, e, s);
    Ok(Prod::new(coeff, s))
}

/// `SharedCoefficients.compute x y`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.SharedCoefficients.compute",
    boxed,
    red_arg(x0, x1, x2, void),
    red_arg_boxed
)]
pub fn entry_shared_coefficients_compute(
    _m: &mut MetaM<'_>,
    x: CoefficientsMap,
    y: CoefficientsMap,
    s: VarState,
) -> Res<Prod<SharedCoefficients, VarState>> {
    Ok(Prod::new(shared_coefficients_compute(x, y), s))
}

/// `CoefficientsMap.toExpr coeff op`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.CoefficientsMap.toExpr", boxed)]
pub fn entry_coefficients_map_to_expr(
    _m: &mut MetaM<'_>,
    coeff: &CoefficientsMap,
    op: Op,
    s: VarState,
) -> Res<Prod<lean_types::Option<Expr>, VarState>> {
    let e = coefficients_map_to_expr(coeff, &op, &s);
    Ok(Prod::new(lean_types::Option::from_option(e), s))
}

/// `proveEqualityByAC x y`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.proveEqualityByAC", boxed)]
pub fn entry_prove_equality_by_ac(m: &mut MetaM<'_>, x: Expr, y: Expr) -> Res<Expr> {
    prove_equality_by_ac(m, x, y)
}

/// `canonicalizeWithSharing P lhs rhs`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing", boxed)]
pub fn entry_canonicalize_with_sharing(
    m: &mut MetaSimpM<'_>,
    p: Expr,
    lhs: Expr,
    rhs: Expr,
) -> Res<Step> {
    canonicalize_with_sharing(m, p, lhs, rhs)
}

/// `canonicalizeWithSharing._lam_0 cls inherited`: `isTracingEnabledFor cls` (the compiled
/// caller passes the context's inherited trace options, which the check reads itself).
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing._lam_0",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_canonicalize_with_sharing_lam_0(
    m: &mut MetaSimpM<'_>,
    cls: Name,
    _inherited: &Obj,
) -> Res<bool> {
    Ok(is_tracing_enabled_for(m.meta_m().inner(), &cls))
}

/// `canonicalizeWithSharing._lam_1 f a b`: `mkApp2 f a b`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing._lam_1")]
pub fn entry_canonicalize_with_sharing_lam_1(f: Expr, a: Expr, b: Expr) -> Expr {
    canonicalize_with_sharing_lam_1(f, a, b)
}

/// `canonicalizeWithSharing._lam_2 op lhs rhs P cache s`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing._lam_2",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn entry_canonicalize_with_sharing_lam_2(
    m: &mut MetaM<'_>,
    op: Op,
    lhs: Expr,
    rhs: Expr,
    p: Expr,
    cache: bool,
    s: VarState,
) -> Res<Prod<Step, VarState>> {
    let (step, s) = canonicalize_with_sharing_lam_2(m, &op, lhs, rhs, p, cache, s)?;
    Ok(Prod::new(step, s))
}

/// `canonicalizeWithSharing._lam_3 _`: the trace node's message.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing._lam_3",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_canonicalize_with_sharing_lam_3(
    m: &mut MetaSimpM<'_>,
    _result: &Obj,
) -> Res<MessageData> {
    canonicalize_with_sharing_lam_3(m)
}

/// `canonicalizeWithSharing._lam_4 lhs rhs isTracingEnabledFor cls false P true ()`: the body
/// under the trace node (the profiler's wall-clock variant).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing._lam_4",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_canonicalize_with_sharing_lam_4(
    m: &mut MetaSimpM<'_>,
    lhs: Expr,
    rhs: Expr,
    _is_tracing_enabled_for: Obj,
    _cls: Name,
    _ff: bool,
    p: Expr,
    _tt: bool,
    _unit: Obj,
) -> Res<Step> {
    canonicalize_with_sharing_k(m, p, lhs, rhs)
}

/// `canonicalizeWithSharing._lam_5 op lhs rhs P cache s`: as `_lam_2`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing._lam_5",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn entry_canonicalize_with_sharing_lam_5(
    m: &mut MetaM<'_>,
    op: Op,
    lhs: Expr,
    rhs: Expr,
    p: Expr,
    cache: bool,
    s: VarState,
) -> Res<Prod<Step, VarState>> {
    let (step, s) = canonicalize_with_sharing_lam_2(m, &op, lhs, rhs, p, cache, s)?;
    Ok(Prod::new(step, s))
}

/// `canonicalizeWithSharing._lam_8 lhs rhs P true cls isTracingEnabledFor ()`: the body under
/// the trace node (the profiler's heartbeat variant).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing._lam_8",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_canonicalize_with_sharing_lam_8(
    m: &mut MetaSimpM<'_>,
    lhs: Expr,
    rhs: Expr,
    p: Expr,
    _tt: bool,
    _cls: Name,
    _is_tracing_enabled_for: Obj,
    _unit: Obj,
) -> Res<Step> {
    canonicalize_with_sharing_k(m, p, lhs, rhs)
}

/// `bvAcNfpost e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfpost", boxed)]
pub fn entry_bv_ac_nfpost(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    bv_ac_nfpost(m, e)
}

/// `bvAcNfTarget mvarId maxSteps`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfTarget", boxed)]
pub fn entry_bv_ac_nf_target(m: &mut MetaM<'_>, mvar_id: MVarId, max_steps: Nat) -> Res<MVarId> {
    bv_ac_nf_target(m, mvar_id, max_steps)
}

/// `bvAcNfTarget._lam_0 _`: `Simp.Methods`' default `pre`, `fun _ => return .continue`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfTarget._lam_0",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_bv_ac_nf_target_lam_0(_m: &mut MetaSimpM<'_>, _e: &Expr) -> Res<Step> {
    Ok(STEP_CONTINUE.get().clone())
}

/// `.continue` (`TransformStep.continue none`).
static TRANSFORM_STEP_CONTINUE: LeanLazy<TransformStep> =
    LeanLazy::new(|| TransformStep::r#continue(lean_types::Option::none()));

/// `bvAcNfTarget._lam_1 _`: `Simp.Methods`' default `dpre`, `fun _ => return .continue`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfTarget._lam_1",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_bv_ac_nf_target_lam_1(_m: &mut MetaSimpM<'_>, _e: &Expr) -> Res<TransformStep> {
    Ok(TRANSFORM_STEP_CONTINUE.get().clone())
}

/// `bvAcNfTarget._lam_2 e`: `Simp.Methods`' default `dpost`, `fun e => return .done e`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfTarget._lam_2",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_bv_ac_nf_target_lam_2(_m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    Ok(TransformStep::done(e))
}

/// `bvAcNfTarget._lam_3 _`: `Simp.Methods`' default `discharge?`, `fun _ => return none`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfTarget._lam_3",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_bv_ac_nf_target_lam_3(
    _m: &mut MetaSimpM<'_>,
    _e: &Expr,
) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::none())
}

/// `bvAcNfHypMeta goal fvarId maxSteps`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfHypMeta", boxed)]
pub fn entry_bv_ac_nf_hyp_meta(
    m: &mut MetaM<'_>,
    goal: MVarId,
    fvar_id: FVarId,
    max_steps: Nat,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(bv_ac_nf_hyp_meta(
        m, goal, fvar_id, max_steps,
    )?))
}

/// `bvAcNfHypMeta._lam_4 maxSteps fvarId pre dpre dpost discharge? goal`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfHypMeta._lam_4",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn entry_bv_ac_nf_hyp_meta_lam_4(
    m: &mut MetaM<'_>,
    max_steps: Nat,
    fvar_id: FVarId,
    pre: Obj,
    dpre: Obj,
    dpost: Obj,
    discharge: Obj,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(bv_ac_nf_hyp_meta_lam_4(
        m, max_steps, fvar_id, pre, dpre, dpost, discharge, goal,
    )?))
}

/// `bvAcNormalizePass._lam_0 start startU`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_bv_ac_normalize_pass_lam_0(
    m: &mut PreProcessM<'_>,
    start: &Nat,
    start_u: usize,
) -> Res<()> {
    bv_ac_normalize_pass_lam_0(m, start, start_u)
}

/// `bvAcNormalizePass._lam_1 goal`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_bv_ac_normalize_pass_lam_1(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(bv_ac_normalize_pass_lam_1(
        m, goal,
    )?))
}

/// `bvAcNormalizePass._lam_2 goal`: the pass's `run'`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass._lam_2",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_bv_ac_normalize_pass_lam_2(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(bv_ac_normalize_pass_run(
        m, goal,
    )?))
}

lean_obj::import! {
    /// `bvAcNormalizePass._lam_2`, the pass's `run'`.
    pap fn bv_ac_normalize_pass_run_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__2___boxed" / 8;
}

/// `bvAcNormalizePass`: `{ name := `bv_ac_nf, run' }`, the AC normalization of every hypothesis.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.AC"
)]
pub fn bv_ac_normalize_pass() -> Pass {
    basic::mk_pass("bv_ac_nf", bv_ac_normalize_pass_run_pap())
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "ac/derived.rs"]
pub mod derived;
