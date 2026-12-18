//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/CollectHyps.lean` (Copyright
//! (c) 2026 Lean FRO, LLC, Apache 2.0): the hypotheses `bv_decide` operates on, collected from the
//! target `bvNormalize`'s `setupTarget` prepared. For an `MVarId` target the propositions of its
//! local context; for a `grind` goal the members of the `True` and `False` classes, equalities to
//! a representative of the relevant classes, and the platform's `numBits`.
//!
//! `CollectM := StateRefT State GoalM` is the `GoalM` handle with the collected hypotheses passed
//! along.

use crate::core::rt::message::{of_expr, of_str};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Hyp, HypApi, HypSource, HypSourceApi, PreProcessStateApi, TargetView,
};
use lean_types::lean::meta::tactic::grind::types::ENodeApi;
use lean_types::monad::{GoalM, PreProcessM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    BOOL = "Bool",
    BIT_VEC = "BitVec",
    UINT8 = "UInt8",
    UINT16 = "UInt16",
    UINT32 = "UInt32",
    UINT64 = "UInt64",
    INT8 = "Int8",
    INT16 = "Int16",
    INT32 = "Int32",
    INT64 = "Int64",
    USIZE = "USize",
    ISIZE = "ISize",
    NUM_BITS = "System.Platform.numBits",
}

/// A local hypothesis of an `MVarId` target (`collectTargetHyps`): its name, its type
/// (`instantiateMVarsS`), the free variable as its proof, and its source.
fn record_local_hyp(s: &mut SymM<'_>, fvar_id: &FVarId) -> Res<Hyp> {
    let name =
        crate::meta::meta_basic::exports::fvar_id_get_user_name(s.inner_mut(), fvar_id.clone())?;
    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(s.inner_mut(), fvar_id.clone())?;
    let ty = crate::sym::instantiate_mvars_s::instantiate_mvars_s(s, ty)?;
    Ok(Hyp::mk(
        name,
        ty,
        Expr::fvar(fvar_id.clone()),
        HypSource::lctx(fvar_id.clone()),
    ))
}

// ----- `collectGoalHyps` (`CollectM`)

fn sym<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut SymM<'a> {
    g.inner_mut().inner_mut().inner_mut()
}

fn meta<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut lean_types::monad::MetaM<'a> {
    sym(g).inner_mut()
}

/// `Grind.getEqc e`: the class of `e` in the goal, unsorted.
fn get_eqc(g: &mut GoalM<'_>, e: &Expr) -> Vec<Expr> {
    let goal = g.with_state(|s| s.clone());
    crate::grind::split_info::entry_goal_get_eqc(&goal, e.clone(), false)
        .iter()
        .cloned()
        .collect()
}

/// `{ name := .anonymous, type, value, source := .grind }`.
fn grind_hyp(ty: Expr, value: Expr) -> Hyp {
    Hyp::mk(Name::anonymous(), ty, value, HypSource::grind())
}

/// The collection state: the hypotheses so far.
struct Collect {
    hyps: Vec<Hyp>,
}

/// `recordHyp hyp`: `hyp` added to the collected hypotheses.
fn record_hyp(c: &mut Collect, hyp: Hyp) {
    c.hyps.push(hyp);
}

/// `collectGoalHyps.collectTrue`: every proposition in the `True` class but `True` itself.
fn collect_true(g: &mut GoalM<'_>, c: &mut Collect) -> Res<()> {
    let true_expr = crate::sym::sym_m::get_true_expr(sym(g))?;
    for prop in get_eqc(g, &true_expr) {
        if slean_leanobj::expr_eq::expr_eqv(&prop, &true_expr) {
            continue;
        }
        let p = crate::grind::goal_types::mk_eq_true_proof(g, prop.clone())?;
        let value = crate::meta::app_builder::exports::mk_of_eq_true(meta(g), p)?;
        record_hyp(c, grind_hyp(prop, value));
    }
    Ok(())
}

/// `collectGoalHyps.collectFalse`: `¬ p` for every `p` in the `False` class but `False` itself.
fn collect_false(g: &mut GoalM<'_>, c: &mut Collect) -> Res<()> {
    let false_expr = crate::sym::sym_m::get_false_expr(sym(g))?;
    for prop in get_eqc(g, &false_expr) {
        if slean_leanobj::expr_eq::expr_eqv(&prop, &false_expr) {
            continue;
        }
        let ty = crate::sym::sym_m::share_common_inc(
            sym(g),
            crate::data::vocab::expr3::mk_not(prop.clone()),
        )?;
        let p = crate::grind::goal_types::mk_eq_false_proof(g, prop)?;
        let value = crate::meta::app_builder::exports::mk_of_eq_false(meta(g), p)?;
        record_hyp(c, grind_hyp(ty, value));
    }
    Ok(())
}

/// `collectGoalHyps.handleEqcWithConstType eqc default getConst`: a constant of the class as its
/// representative, else `default`.
fn handle_eqc_with_const_type(
    eqc: &[Expr],
    default: &Expr,
    is_const: impl Fn(&Expr) -> bool,
) -> Option<Expr> {
    match eqc.iter().find(|e| is_const(e)) {
        Some(constant) => Some(constant.clone()),
        None => Some(default.clone()),
    }
}

/// `match_expr`'s test for `C` (the type with its annotations cleaned up).
fn is_const_of(e: &Expr, n: &Name) -> bool {
    crate::data::vocab::expr::is_const_of(e, n)
}

/// `collectGoalHyps.analyzeClass eqc`: the representative the class `eqc` is collected against,
/// `none` when its type is not one `bv_decide` handles. The class's first element is inspected,
/// its root is the default representative.
fn analyze_class(g: &mut GoalM<'_>, eqc: &[Expr]) -> Res<Option<Expr>> {
    use crate::sym::lit_values::{get_bitvec_value, get_int_value, get_nat_value};
    let elem = &eqc[0];
    let root = crate::grind::goal_types::get_root_enode(g, elem)?
        .self_()
        .clone();
    let root = &root;
    let ty = crate::sym::infer_type::infer_type(sym(g), elem.clone())?;
    let t = crate::data::vocab::expr2::cleanup_annotations(ty.clone());
    let nat_const = |e: &Expr| get_nat_value(e).is_some();
    let int_const = |e: &Expr| get_int_value(e).is_some();
    if is_const_of(&t, BOOL.get()) {
        if crate::grind::goal_types::entry_is_eq_bool_true(g, elem.clone())? {
            return Ok(Some(crate::sym::sym_m::get_bool_true_expr(sym(g))?));
        }
        if crate::grind::goal_types::entry_is_eq_bool_false(g, elem.clone())? {
            return Ok(Some(crate::sym::sym_m::get_bool_false_expr(sym(g))?));
        }
        return Ok(Some(root.clone()));
    }
    if let ExprView::App { r#fn: f, arg: w } = t.view() {
        if is_const_of(
            &crate::data::vocab::expr2::cleanup_annotations(f.clone()),
            BIT_VEC.get(),
        ) {
            if get_nat_value(w).is_none() {
                return Ok(None);
            }
            return Ok(handle_eqc_with_const_type(eqc, root, |e| {
                get_bitvec_value(e).is_some()
            }));
        }
    }
    let unsigned = [
        UINT8.get(),
        UINT16.get(),
        UINT32.get(),
        UINT64.get(),
        USIZE.get(),
    ];
    if unsigned.iter().any(|n| is_const_of(&t, n)) {
        return Ok(handle_eqc_with_const_type(eqc, root, nat_const));
    }
    let signed = [
        INT8.get(),
        INT16.get(),
        INT32.get(),
        INT64.get(),
        ISIZE.get(),
    ];
    if signed.iter().any(|n| is_const_of(&t, n)) {
        return Ok(handle_eqc_with_const_type(eqc, root, int_const));
    }
    let f = crate::data::vocab::expr::get_app_fn_prime(&ty);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(None);
    };
    let decl_name = decl_name.clone();
    if !crate::sym::bv_decide::attr::is_potential_type_analysis_type(
        meta(g).inner_mut(),
        &decl_name,
    )? {
        return Ok(None);
    }
    for e in eqc {
        if crate::meta::dec_level::exports::is_constructor_app(meta(g), e.clone())? {
            return Ok(Some(e.clone()));
        }
    }
    Ok(Some(root.clone()))
}

/// `collectGoalHyps.collectRelevantEqualities`: for each class (`Grind.getEqcs`) that has a
/// representative, `e = representative` for the other members (of the same type when the class has
/// heterogeneous equalities).
fn collect_relevant_equalities(g: &mut GoalM<'_>, c: &mut Collect) -> Res<()> {
    let eqcs = crate::grind::split_info::get_eqcs(g)?;
    for eqc in eqcs.iter() {
        let eqc: Vec<Expr> = eqc.iter().cloned().collect();
        let Some(representative) = analyze_class(g, &eqc)? else {
            continue;
        };
        let root = crate::grind::goal_types::get_root_enode(g, &eqc[0])?;
        let homogeneous = !root.heq_proofs();
        for e in eqc {
            if slean_leanobj::expr_eq::expr_eqv(&e, &representative) {
                continue;
            }
            if !homogeneous
                && !crate::grind::goal_types::has_same_type(
                    meta(g),
                    e.clone(),
                    representative.clone(),
                )?
            {
                continue;
            }
            let eq = crate::meta::app_builder::exports::mk_eq(
                meta(g),
                e.clone(),
                representative.clone(),
            )?;
            let ty = crate::sym::sym_m::share_common_inc(sym(g), eq)?;
            let value = crate::grind::proof::mk_eq_proof(g, e, representative.clone())?;
            record_hyp(c, grind_hyp(ty, value));
        }
    }
    Ok(())
}

/// `collectGoalHyps.collectNumBits`: `numBits = n` when the class of `System.Platform.numBits`
/// has a numeral.
fn collect_num_bits(g: &mut GoalM<'_>, c: &mut Collect) -> Res<()> {
    let num_bits = crate::sym::sym_m::share_common_inc(
        sym(g),
        Expr::r#const(NUM_BITS.get().clone(), lean_types::List::nil()),
    )?;
    let eqc = get_eqc(g, &num_bits);
    if eqc.is_empty() {
        return Ok(());
    }
    if let Some(constant) = eqc
        .into_iter()
        .find(|e| crate::sym::lit_values::get_nat_value(e).is_some())
    {
        let eq =
            crate::meta::app_builder::exports::mk_eq(meta(g), num_bits.clone(), constant.clone())?;
        let ty = crate::sym::sym_m::share_common_inc(sym(g), eq)?;
        let value = crate::grind::proof::mk_eq_proof(g, num_bits, constant)?;
        record_hyp(c, grind_hyp(ty, value));
    }
    Ok(())
}

/// `collectGoalHyps`: the hypotheses the goal's equivalence classes give.
pub fn collect_goal_hyps(g: &mut GoalM<'_>) -> Res<Vec<Hyp>> {
    let mut c = Collect { hyps: Vec::new() };
    collect_true(g, &mut c)?;
    collect_false(g, &mut c)?;
    collect_relevant_equalities(g, &mut c)?;
    collect_num_bits(g, &mut c)?;
    Ok(c.hyps)
}

// ----- Setting up the target

/// `mvarId.withContext x` in `SymM`.
fn with_mvar_context<R>(
    s: &mut SymM<'_>,
    id: &MVarId,
    x: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), id.clone())?;
    let ctx = s
        .inner()
        .ctx()
        .clone()
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    crate::sym::sym_m::with_meta_ctx_sym(s, &ctx, x)
}

/// The target's hypotheses: an `MVarId` target's local propositions, a grind goal's classes (the
/// goal `GoalM.run` returns dropped).
fn target_hyps(m: &mut PreProcessM<'_>) -> Res<Vec<Hyp>> {
    let target = m.with_state(|s| s.target().clone());
    match target.view() {
        TargetView::MvarIdTarget { mvar } => {
            let s = m.inner_mut().inner_mut().inner_mut();
            with_mvar_context(s, mvar, |s| {
                let fvars = crate::meta::tactic_util::exports::get_prop_hyps(s.inner_mut())?;
                let mut hyps = Vec::with_capacity(fvars.len());
                for fvar_id in fvars.iter() {
                    hyps.push(record_local_hyp(s, fvar_id)?);
                }
                Ok(hyps)
            })
        }
        TargetView::GrindTarget { goal } => {
            let (hyps, _) =
                super::basic::goal_m_run(m.inner_mut(), goal.clone(), collect_goal_hyps)?;
            Ok(hyps)
        }
        TargetView::_Phantom(..) => unreachable!(),
    }
}

/// `PreProcessM.collectTargetHyps`: the target's hypotheses as the ones the pipeline works on.
pub fn collect_target_hyps(m: &mut PreProcessM<'_>) -> Res<()> {
    let hypotheses = target_hyps(m)?;
    let hs = hypotheses.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| Ok(of_str("Collected initial hypotheses")),
        move |m| {
            for hyp in &hs {
                let ty = hyp.r#type().clone();
                crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || of_expr(&ty))?;
            }
            Ok(())
        },
        true,
        "",
    )?;
    let arr = LArray::from_vec(hypotheses);
    m.state().update(|s| s.with_hypotheses(arr));
    Ok(())
}

/// `PreProcessM.collectTargetHyps`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.collectTargetHyps",
    boxed
)]
pub fn entry_collect_target_hyps(m: &mut PreProcessM<'_>) -> Res<()> {
    collect_target_hyps(m)
}

/// `collectGoalHyps`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps.0.Lean.Meta.Tactic.BVDecide.Normalize.collectGoalHyps",
    boxed
)]
pub fn entry_collect_goal_hyps(g: &mut GoalM<'_>) -> Res<LArray<Hyp>> {
    collect_goal_hyps(g).map(LArray::from_vec)
}
