//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Normalize/CollectHyps.lean` (Copyright
//! (c) 2026 Lean FRO, LLC, Apache 2.0): the hypotheses `bv_decide` operates on, collected from the
//! target. For an `MVarId` target the whole local context (after `intros; by_contra`); for a
//! `grind` goal the members of the `True` and `False` classes, equalities to a representative of
//! the relevant classes, and the platform's `numBits`.
//!
//! `CollectM := ReaderT BVDecideConfig StateRefT State GoalM` is the `GoalM` handle with the
//! configuration and the collected hypotheses passed along.

use crate::core::rt::message::{MessageData, of_expr, of_str};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::sym::intro::{IntrosResult, IntrosResultView};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi, Target, TargetView,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{
    Hyp, HypApi, HypSource, HypSourceApi,
};
use lean_types::lean::meta::tactic::grind::types::{ENodeApi, Goal, GoalApi, GoalStateApi};
use lean_types::lean_std::tactic::bv_decide::syntax::{BVDecideConfig, BVDecideConfigApi};
use lean_types::monad::{GoalM, GrindM, PreProcessM, SymM};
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

/// `recordLocalHyp fvarId`: the hypothesis' name, its type (`instantiateMVarsS`), the free
/// variable as its proof, and its source.
pub fn record_local_hyp(s: &mut SymM<'_>, fvar_id: &FVarId) -> Res<Hyp> {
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

/// `recordLocalHyp fvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps.0.Lean.Meta.Tactic.BVDecide.Normalize.recordLocalHyp",
    boxed
)]
pub fn entry_record_local_hyp(s: &mut SymM<'_>, fvar_id: FVarId) -> Res<Hyp> {
    record_local_hyp(s, &fvar_id)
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

/// The collection state: the configuration and the hypotheses so far.
struct Collect<'c> {
    cfg: &'c BVDecideConfig,
    hyps: Vec<Hyp>,
}

/// `recordHyp hyp`: `hyp` added to the collected hypotheses.
fn record_hyp(c: &mut Collect<'_>, hyp: Hyp) {
    c.hyps.push(hyp);
}

/// `collectGoalHyps.collectTrue`: every proposition in the `True` class but `True` itself.
fn collect_true(g: &mut GoalM<'_>, c: &mut Collect<'_>) -> Res<()> {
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
fn collect_false(g: &mut GoalM<'_>, c: &mut Collect<'_>) -> Res<()> {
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

/// `collectGoalHyps.handleEqcWithConstType default getConst`: a constant of the class as its
/// representative, else `default`.
fn handle_eqc_with_const_type(
    g: &mut GoalM<'_>,
    default: &Expr,
    is_const: impl Fn(&Expr) -> bool,
) -> Option<Expr> {
    let eqc = get_eqc(g, default);
    match eqc.into_iter().find(|e| is_const(e)) {
        Some(constant) => Some(constant),
        None => Some(default.clone()),
    }
}

/// `collectGoalHyps.withFixedInt x`: `x` when fixed-width integers are supported.
fn with_fixed_int(c: &Collect<'_>, x: impl FnOnce() -> Option<Expr>) -> Option<Expr> {
    if c.cfg.fixed_int() { x() } else { None }
}

/// `match_expr`'s test for `C` (the type with its annotations cleaned up).
fn is_const_of(e: &Expr, n: &Name) -> bool {
    crate::data::vocab::expr::is_const_of(e, n)
}

/// `collectGoalHyps.analyzeClass root`: the representative the class of `root` is collected
/// against, `none` when its type is not one `bv_decide` handles.
fn analyze_class(g: &mut GoalM<'_>, c: &Collect<'_>, root: &Expr) -> Res<Option<Expr>> {
    use crate::sym::lit_values::{get_bitvec_value, get_int_value, get_nat_value};
    let ty = crate::sym::infer_type::infer_type(sym(g), root.clone())?;
    let t = crate::data::vocab::expr2::cleanup_annotations(ty.clone());
    let nat_const = |e: &Expr| get_nat_value(e).is_some();
    let int_const = |e: &Expr| get_int_value(e).is_some();
    if is_const_of(&t, BOOL.get()) {
        if crate::grind::goal_types::entry_is_eq_bool_true(g, root.clone())? {
            return Ok(Some(crate::sym::sym_m::get_bool_true_expr(sym(g))?));
        }
        if crate::grind::goal_types::entry_is_eq_bool_false(g, root.clone())? {
            return Ok(Some(crate::sym::sym_m::get_bool_false_expr(sym(g))?));
        }
        return Ok(Some(root.clone()));
    }
    if let ExprView::App { r#fn: f, arg: w } = t.view() {
        if is_const_of(
            &crate::data::vocab::expr2::cleanup_annotations(f.clone()),
            BIT_VEC.get(),
        ) {
            if !crate::sym::lit_values::is_nat_value(w) {
                return Ok(None);
            }
            return Ok(handle_eqc_with_const_type(g, root, |e| {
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
        return Ok(with_fixed_int(c, || {
            handle_eqc_with_const_type(g, root, nat_const)
        }));
    }
    let signed = [
        INT8.get(),
        INT16.get(),
        INT32.get(),
        INT64.get(),
        ISIZE.get(),
    ];
    if signed.iter().any(|n| is_const_of(&t, n)) {
        return Ok(with_fixed_int(c, || {
            handle_eqc_with_const_type(g, root, int_const)
        }));
    }
    let f = crate::data::vocab::expr::get_app_fn_prime(&ty);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(None);
    };
    let decl_name = decl_name.clone();
    if !crate::sym::bv_decide::attr::is_potential_type_analysis_type(
        meta(g).inner_mut(),
        c.cfg,
        &decl_name,
    )? {
        return Ok(None);
    }
    for e in get_eqc(g, root) {
        if crate::meta::dec_level::exports::is_constructor_app(meta(g), e.clone())? {
            return Ok(Some(e));
        }
    }
    Ok(Some(root.clone()))
}

/// `collectGoalHyps.collectRelevantEqualities`: for each root whose class has a representative,
/// `e = representative` for the other members (of the same type when the class has
/// heterogeneous equalities).
fn collect_relevant_equalities(g: &mut GoalM<'_>, c: &mut Collect<'_>) -> Res<()> {
    use lean_types::lean::data::persistent_array::PersistentArray;
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let exprs = PersistentArray::<Expr>::from_obj(::lean_obj::retype(
        crate::grind::goal_types::get_exprs(g)?,
    ));
    let roots: Vec<Expr> = exprs.foldl(Vec::new(), |mut v, e| {
        v.push(e.clone());
        v
    });
    for root in roots {
        let goal = g.with_state(|s| s.clone());
        let node = crate::grind::goal_types::goal_get_enode(meta(g), &goal, root.clone())?;
        if !crate::grind::types_misc::enode_is_root(&node) {
            continue;
        }
        let Some(representative) = analyze_class(g, c, &root)? else {
            continue;
        };
        let homogeneous = !node.heq_proofs();
        for e in get_eqc(g, &root) {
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
fn collect_num_bits(g: &mut GoalM<'_>, c: &mut Collect<'_>) -> Res<()> {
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
        .find(|e| crate::sym::lit_values::is_nat_value(e))
    {
        let eq =
            crate::meta::app_builder::exports::mk_eq(meta(g), num_bits.clone(), constant.clone())?;
        let ty = crate::sym::sym_m::share_common_inc(sym(g), eq)?;
        let value = crate::grind::proof::mk_eq_proof(g, num_bits, constant)?;
        record_hyp(c, grind_hyp(ty, value));
    }
    Ok(())
}

/// `collectGoalHyps cfg`: the hypotheses the goal's equivalence classes give.
pub fn collect_goal_hyps(g: &mut GoalM<'_>, cfg: &BVDecideConfig) -> Res<Vec<Hyp>> {
    let mut c = Collect {
        cfg,
        hyps: Vec::new(),
    };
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

/// `symByContradiction goal`: `intros`, then the goal turned into `False` (`exfalso` for a
/// non-proposition, `by_contra` and an introduction otherwise), with the introduced variables.
pub fn sym_by_contradiction(s: &mut SymM<'_>, goal: MVarId) -> Res<(Vec<FVarId>, MVarId)> {
    let (fvar_ids, goal): (Vec<FVarId>, MVarId) =
        match crate::sym::intro::intros(s, goal.clone(), &LArray::new(), true)?.view() {
            IntrosResultView::Goal { new_decls, mvar_id } => {
                (new_decls.iter().cloned().collect(), mvar_id.clone())
            }
            _ => (Vec::new(), goal),
        };
    let g = goal.clone();
    with_mvar_context(s, &g, move |s| {
        let goal_type = crate::meta::tactic_util::exports::get_type(s.inner_mut(), goal.clone())?;
        if !crate::meta::infer_type::exports::is_prop(s.inner_mut(), goal_type.clone())? {
            let goal = crate::meta::meta_tactic::apply::exports::exfalso(s.inner_mut(), goal)?;
            let goal = crate::sym::util::preprocess_mvar(s, goal)?;
            return Ok((fvar_ids, goal));
        }
        if crate::data::vocab::expr2::is_false(goal_type) {
            return Ok((fvar_ids, goal));
        }
        let Some(goal) = crate::grind::util::mvar_id_by_contra_q(s.inner_mut(), goal)?
            .get()
            .cloned()
        else {
            // `unreachable!`: Lean reports it, then runs `SymM`'s default action.
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &lean_obj::LString::new("Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps"),
                &lean_obj::LString::new(
                    "_private.Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps.0.Lean.Meta.Tactic.BVDecide.Normalize.symByContradiction",
                ),
                lean_obj::Nat::small(200),
                lean_obj::Nat::small(37),
                &lean_obj::LString::new("unreachable code has been reached"),
            );
            lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0)),
                msg,
            );
            return crate::sym::sym_m::throw_error(s, of_str("<SymM default value>"));
        };
        let goal = crate::sym::util::preprocess_mvar(s, goal)?;
        let r: IntrosResult = crate::sym::intro::intro_n(s, goal, 1, true)?;
        let IntrosResultView::Goal { new_decls, mvar_id } = r.view() else {
            return crate::sym::sym_m::throw_error(
                s,
                of_str("`bv_decide` failed to introduce the negated goal"),
            );
        };
        let mut all = fvar_ids;
        all.extend(new_decls.iter().cloned());
        Ok((all, mvar_id.clone()))
    })
}

/// `setupGrindTarget goal`: `intros; by_contra` on the goal's metavariable.
pub fn setup_grind_target(g: &mut GrindM<'_>, goal: Goal) -> Res<(Vec<FVarId>, Goal)> {
    let (fvar_ids, mvar_id) =
        sym_by_contradiction(g.inner_mut().inner_mut(), goal.mvar_id().clone())?;
    Ok((fvar_ids, goal.with_mvar_id(mvar_id)))
}

/// `collectMVarHyps g`: the goal `g` prepared (`intros; by_contra`), with its propositional
/// hypotheses.
pub fn collect_mvar_hyps(s: &mut SymM<'_>, g: MVarId) -> Res<(Vec<Hyp>, MVarId)> {
    let g = crate::sym::util::preprocess_mvar(s, g)?;
    let (_, g) = sym_by_contradiction(s, g)?;
    let hyps = with_mvar_context(s, &g, |s| {
        let fvars = crate::meta::tactic_util::exports::get_prop_hyps(s.inner_mut())?;
        let mut hyps = Vec::with_capacity(fvars.len());
        for fvar_id in fvars.iter() {
            hyps.push(record_local_hyp(s, fvar_id)?);
        }
        Ok(hyps)
    })?;
    Ok((hyps, g))
}

/// `setupTarget`: the target prepared, and its hypotheses; `none` when a grind goal is already
/// inconsistent.
fn setup_target(m: &mut PreProcessM<'_>) -> Res<Option<Vec<Hyp>>> {
    let target = m.with_state(|s| s.target().clone());
    match target.view() {
        TargetView::HypTarget { hyps, .. } => Ok(Some(hyps.iter().cloned().collect())),
        TargetView::MvarIdTarget { mvar } => {
            let s = m.inner_mut().inner_mut().inner_mut();
            let (hyps, g) = collect_mvar_hyps(s, mvar.clone())?;
            let t = Target::mvar_id_target(g);
            m.state().update(|st| st.with_target(t));
            Ok(Some(hyps))
        }
        TargetView::GrindTarget { goal } => {
            let is_push = super::basic::mode_is_push(m.ctx().mode());
            let (introduced, g) = if is_push {
                (Vec::new(), goal.clone())
            } else {
                setup_grind_target(m.inner_mut(), goal.clone())?
            };
            if g.to_goal_state().inconsistent() {
                return Ok(None);
            }
            let cfg = m.ctx().config().clone();
            let (hyps, g) = super::basic::goal_m_run(m.inner_mut(), g, move |gm| {
                let mut hypotheses = collect_goal_hyps(gm, &cfg)?;
                for fvar_id in introduced {
                    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(
                        meta(gm),
                        fvar_id.clone(),
                    )?;
                    if !crate::meta::infer_type::exports::is_prop(meta(gm), ty)? {
                        continue;
                    }
                    let name = crate::meta::meta_basic::exports::fvar_id_get_user_name(
                        meta(gm),
                        fvar_id.clone(),
                    )?;
                    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(
                        meta(gm),
                        fvar_id.clone(),
                    )?;
                    let ty = crate::grind::simp::preprocess_light(gm, ty)?;
                    hypotheses.push(Hyp::mk(
                        name,
                        ty,
                        Expr::fvar(fvar_id.clone()),
                        HypSource::lctx(fvar_id),
                    ));
                }
                Ok(hypotheses)
            })?;
            let t = Target::grind_target(g);
            m.state().update(|st| st.with_target(t));
            Ok(Some(hyps))
        }
        TargetView::_Phantom(..) => unreachable!(),
    }
}

/// `PreProcessM.collectTargetHyps`: the target's hypotheses as the ones the pipeline works on;
/// `true` when the target is already closed.
pub fn collect_target_hyps(m: &mut PreProcessM<'_>) -> Res<bool> {
    let Some(hypotheses) = setup_target(m)? else {
        return Ok(true);
    };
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
    Ok(false)
}

/// `PreProcessM.collectTargetHyps`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.collectTargetHyps",
    boxed
)]
pub fn entry_collect_target_hyps(m: &mut PreProcessM<'_>) -> Res<bool> {
    collect_target_hyps(m)
}

/// `collectMVarHyps g`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.collectMVarHyps", boxed)]
pub fn entry_collect_mvar_hyps(
    s: &mut SymM<'_>,
    g: MVarId,
) -> Res<lean_types::Prod<LArray<Hyp>, MVarId>> {
    let (hyps, g) = collect_mvar_hyps(s, g)?;
    Ok(lean_types::Prod::new(LArray::from_vec(hyps), g))
}

/// `collectGoalHyps cfg`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps.0.Lean.Meta.Tactic.BVDecide.Normalize.collectGoalHyps",
    boxed
)]
pub fn entry_collect_goal_hyps(g: &mut GoalM<'_>, cfg: &BVDecideConfig) -> Res<LArray<Hyp>> {
    collect_goal_hyps(g, cfg).map(LArray::from_vec)
}

/// `symByContradiction goal`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps.0.Lean.Meta.Tactic.BVDecide.Normalize.symByContradiction",
    boxed
)]
pub fn entry_sym_by_contradiction(
    s: &mut SymM<'_>,
    goal: MVarId,
) -> Res<lean_types::Prod<LArray<FVarId>, MVarId>> {
    let (fvars, goal) = sym_by_contradiction(s, goal)?;
    Ok(lean_types::Prod::new(LArray::from_vec(fvars), goal))
}

/// `setupGrindTarget goal`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps.0.Lean.Meta.Tactic.BVDecide.Normalize.setupGrindTarget", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_setup_grind_target(
    g: &mut GrindM<'_>,
    goal: Goal,
) -> Res<lean_types::Prod<LArray<FVarId>, Goal>> {
    let (fvars, goal) = setup_grind_target(g, goal)?;
    Ok(lean_types::Prod::new(LArray::from_vec(fvars), goal))
}

/// `setupTarget`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps.0.Lean.Meta.Tactic.BVDecide.Normalize.setupTarget",
    boxed
)]
pub fn entry_setup_target(m: &mut PreProcessM<'_>) -> Res<lean_types::Option<LArray<Hyp>>> {
    Ok(match setup_target(m)? {
        Some(h) => lean_types::Option::some(LArray::from_vec(h)),
        None => lean_types::Option::none(),
    })
}

#[allow(dead_code)]
fn _unused(_: MessageData) {}
