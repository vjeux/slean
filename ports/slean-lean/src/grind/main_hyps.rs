//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Main.lean`, the hypotheses' processing:
//! `processHypotheses` (when `Config.revert := false`, the local declarations from
//! `goal.nextDeclIdx` preprocessed and added to the goal, at most `num?` of them) and
//! `assertExtra` (the extra facts and theorems of the parameters).
//!
//! Safe code over the `GrindM` / `GoalM` handles and lean-types views; entries from export!.

use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
use crate::name;
use lean_obj::Nat;
use lean_obj::monad::{MonadHandle, StateLayer};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::tactic::grind::types::{Goal, GoalApi, GoalStateApi};
use lean_types::lean::meta::tactic::simp::types::ResultApi;
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::persistent_array::PersistentArrayExt;

name! {
    EQ_MP = "Eq.mp",
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// `processHypotheses.go` (the `ExceptT Unit` interruption is an early return that skips the
/// final `setNextDeclToEnd`).
fn go(g: &mut GoalM<'_>, goal: &Goal, num: &Option<Nat>) -> Res<()> {
    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(
        crate::grind::handles::meta(g),
        goal.mvar_id().clone(),
    )?;
    let decls: PersistentArray<LOption<LocalDecl>> = decl.lctx().decls().clone();
    let next = goal.to_goal_state().next_decl_idx().clone();
    let start = next.to_u64().unwrap_or(u64::MAX) as usize;
    for i in start..PersistentArrayExt::size(&decls) {
        let Some(local_decl) = decls.get(i).and_then(|o| o.get().cloned()) else {
            continue;
        };
        if crate::grind::goal_types::is_inconsistent(g)? {
            crate::grind::goal_limits::set_next_decl_to_end(g)?;
            return Ok(());
        }
        if let Some(num) = num {
            let idx = crate::data::vocab::local_context::index(&local_decl);
            if idx >= next.add(num) {
                g.state().update(move |goal| {
                    let gs = goal.to_goal_state().clone().with_next_decl_idx(idx);
                    goal.with_to_goal_state(gs)
                });
                return Ok(());
            }
        }
        if !crate::data::vocab::local_context::is_implementation_detail(&local_decl) {
            let ty = crate::data::vocab::local_context::ty(&local_decl);
            if crate::grind::meta_calls::is_prop(crate::grind::handles::meta(g), ty.clone())? {
                let r = crate::grind::intro::preprocess_hypothesis(g, ty.clone())?;
                let fvar = crate::data::vocab::local_context::to_expr(local_decl.clone());
                let proof = match r.proof_q().get() {
                    None => fvar,
                    Some(h) => {
                        let c =
                            Expr::r#const(EQ_MP.get().clone(), List::from_vec(vec![Level::zero()]));
                        [ty, r.expr().clone(), h.clone(), fvar]
                            .into_iter()
                            .fold(c, Expr::app)
                    }
                };
                crate::grind::core::add(g, r.expr().clone(), proof, Nat::small(0))?;
            } else {
                crate::grind::types_misc::internalize_local_decl(g, local_decl)?;
            }
        }
    }
    crate::grind::goal_limits::set_next_decl_to_end(g)
}

/// `processHypotheses goal num?`: the goal after its pending local declarations were added.
pub fn process_hypotheses(m: &mut GrindM<'_>, goal: Goal, num: Option<Nat>) -> Res<Goal> {
    let id = goal.mvar_id().clone();
    let ctx = grind_meta(m).with_mvar_context(&id, |mm| Ok(mm.ctx().clone()))?;
    let mut m2 = m.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    let g0 = goal.clone();
    let (r, g) = StateLayer::run(goal, m2.reborrow(), |sl| -> Res<()> {
        let mut g = sl.reborrow();
        go(&mut g, &g0, &num)
    });
    r?;
    Ok(g)
}

/// `processHypotheses`'s C entry signature.
pub fn entry_process_hypotheses(m: &mut GrindM<'_>, goal: Goal, num: LOption<Nat>) -> Res<Goal> {
    process_hypotheses(m, goal, num.get().cloned())
}

/// `assertExtra params`: the parameters' extra facts asserted, and their extra E-matching and
/// injectivity theorems activated (generation 0).
pub fn assert_extra(
    g: &mut GoalM<'_>,
    params: &lean_types::lean::meta::tactic::grind::main::Params,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, InjectiveTheorem};
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    use lean_types::lean::meta::tactic::grind::types::{EMatchDiagSource, SplitSource};
    fn items<T: Clone>(o: &lean_obj::Obj) -> Vec<T>
    where
        T: lean_obj::Value,
    {
        use lean_obj::Value;
        let a = PersistentArray::<T>::cast_ref(o);
        (0..PersistentArrayExt::size(a))
            .filter_map(|i| a.get(i).cloned())
            .collect()
    }
    for proof in items::<Expr>(params.extra_facts()) {
        let prop =
            crate::grind::meta_calls::infer_type(crate::grind::handles::meta(g), proof.clone())?;
        crate::grind::goal_limits::add_new_raw_fact(
            g,
            proof,
            prop,
            Nat::small(0),
            SplitSource::input(),
            EMatchDiagSource::other(),
        )?;
    }
    for thm in items::<EMatchTheorem>(params.extra()) {
        crate::grind::internalize_thms::activate_theorem(g, thm, Nat::small(0))?;
    }
    for thm in items::<InjectiveTheorem>(params.extra_inj()) {
        crate::grind::internalize_thms::activate_injective_theorem(g, thm, Nat::small(0))?;
    }
    Ok(())
}

name! {
    EQ_MPR = "Eq.mpr",
}

/// `discharge? e` (private, `Main.lean`): the legacy normalizer's `simp` discharger, without
/// assumptions: `e` simplified, then closed by `rfl` (through `Eq.mpr`) or by `True`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Main.0.Lean.Meta.Grind.discharge?",
    boxed
)]
pub fn discharge_q(m: &mut lean_types::monad::MetaSimpM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    let e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let r = crate::simp::main::exports::simp_impl(m, e.clone())?;
    if let Some(p) = crate::simp::rewrite::exports::discharge_rfl(m, r.expr().clone())?.get() {
        let p = p.clone();
        let meta = m.inner_mut().inner_mut();
        let h = crate::simp::types::exports::result_get_proof(meta, r.clone())?;
        let c = Expr::r#const(EQ_MPR.get().clone(), List::from_vec(vec![Level::zero()]));
        return Ok(LOption::some(
            [e, r.expr().clone(), h, p].into_iter().fold(c, Expr::app),
        ));
    }
    if crate::data::vocab::expr2::is_true(r.expr().clone()) {
        let meta = m.inner_mut().inner_mut();
        let h = crate::simp::types::exports::result_get_proof(meta, r)?;
        return Ok(LOption::some(
            crate::meta::app_builder::exports::mk_of_eq_true(meta, h)?,
        ));
    }
    Ok(LOption::none())
}

/// `initENodeCore e interpreted ctor` (private): a builtin term's E-node (generation 0, no
/// function congruence), its head constant recorded among the indices found.
pub fn init_enode_core(g: &mut GoalM<'_>, e: Expr, interpreted: bool, ctor: bool) -> Res<()> {
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::head_index::{HeadIndex, HeadIndexApi};
    if let ExprView::Const { decl_name, .. } = e.view() {
        let k = HeadIndex::r#const(decl_name.clone());
        crate::grind::internalize::update_indices_found(g, k)?;
    }
    crate::grind::goal_types::mk_enode_core(g, e, interpreted, ctor, Nat::small(0), false)
}

/// `mkCleanState mvarId` (private): the user names of the goal's local context, when names are
/// cleaned up (`Config.clean`).
pub fn mk_clean_state(
    m: &mut GrindM<'_>,
    mvar_id: &lean_types::lean::expr::MVarId,
) -> Res<lean_types::lean::meta::tactic::grind::types::CleanState> {
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use lean_types::lean::meta::tactic::grind::types::{CleanState, CleanStateApi};
    use slean_rt::containers::phash_map::PersistentHashMapExt;
    use slean_rt::containers::phash_set::PersistentHashSetExt;
    let ctx = grind_meta(m).with_mvar_context(mvar_id, |mm| Ok(mm.ctx().clone()))?;
    let empty_next =
        || PersistentHashMap::<lean_types::init::prelude::Name, Nat>::empty().into_obj();
    if !crate::grind::grind_m::get_config(m)?.clean() {
        let used = PersistentHashSet::<lean_types::init::prelude::Name>::empty();
        return Ok(CleanState::mk(used.into_obj(), empty_next()));
    }
    use lean_types::lean::meta::basic::ContextApi;
    let decls: PersistentArray<LOption<LocalDecl>> = {
        use lean_types::lean::local_context::LocalContextApi;
        ctx.lctx().decls().clone()
    };
    let mut used = PersistentHashSet::<lean_types::init::prelude::Name>::empty();
    for i in 0..PersistentArrayExt::size(&decls) {
        if let Some(d) = decls.get(i).and_then(|o| o.get().cloned()) {
            used = used.insert(crate::data::vocab::local_context::user_name(&d));
        }
    }
    Ok(CleanState::mk(used.into_obj(), empty_next()))
}

crate::name! {
    GRIND_TAG = "grind",
}

/// `initCore mvarId` (private): the goal prepared (accessible names, reverted hypotheses,
/// reducible definitions unfolded, beta-reduced, irrelevant metadata erased, its tag suffixed with
/// `grind`), its `Goal` made,
/// and, without reverting, its hypotheses processed.
pub fn init_core(m: &mut GrindM<'_>, mvar_id: lean_types::lean::expr::MVarId) -> Res<Goal> {
    use lean_types::init::grind::config::ConfigApi;
    let config = crate::grind::grind_m::get_config(m)?;
    let mvar_id = if config.clean() || !config.revert() {
        mvar_id
    } else {
        crate::grind::mark_accessible::mvar_id_mark_accessible(grind_meta(m), mvar_id)?
    };
    let mvar_id = if config.revert() {
        crate::meta::meta_tactic::revert::exports::revert_all(grind_meta(m), mvar_id)?
    } else {
        mvar_id
    };
    let mvar_id = crate::grind::util::mvar_id_unfold_reducible(grind_meta(m), mvar_id)?;
    let mvar_id = crate::grind::util::mvar_id_beta_reduce(grind_meta(m), mvar_id)?;
    // `have` wraps the goal type in `mdata` (`noImplicitLambda`), which would hide an implication
    // or a universal quantifier from `introNext`.
    let mvar_id = crate::grind::util::mvar_id_erase_irrelevant_mdata(grind_meta(m), mvar_id)?;
    crate::meta::tactic_util::exports::append_tag_suffix(
        grind_meta(m),
        mvar_id.clone(),
        GRIND_TAG.get(),
    )?;
    let goal = crate::grind::main_run::mk_goal_core(m, mvar_id)?;
    if config.revert() {
        Ok(goal)
    } else {
        process_hypotheses(m, goal, None)
    }
}

/// `(e.collectMVars {}).result`: the metavariables of `e` in first-occurrence order.
pub(crate) fn collect_mvars_of(e: &Expr) -> Vec<lean_types::lean::expr::MVarId> {
    use lean_types::lean::util::collect_m_vars::{State, StateApi};
    use slean_rt::containers::{HashSetExt, TreeSetExt};
    let s0 = State::mk(
        lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        lean_obj::LArray::from_vec(Vec::new()),
    );
    crate::data::util::collect_mvars::collect_mvars(s0, e.clone())
        .result()
        .iter()
        .cloned()
        .collect()
}

<<<<<<< branch
/// `resolveDelayedMVarAssignments e` (private): `e` with the delayed assignments created inside
/// the current `withNewMCtxDepth` block resolved (`instantiateMVarsResolvingDelayed`), an
/// unresolved metavariable at the current depth an error.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Main.0.Lean.Meta.Grind.resolveDelayedMVarAssignments",
    boxed
)]
||||||| base
/// `resolveDelayedMVarAssignments.go e` (private): every delayed assignment at the current depth
/// whose pending metavariable is assigned turned into an assignment (its value resolved first),
/// then `e` instantiated.
fn resolve_delayed_go(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::metavar_context::{
        DelayedMetavarAssignmentApi, MetavarContextApi, MetavarDeclApi,
    };
    use slean_rt::containers::PersistentHashMapExt;
    let mctx = m.mctx();
    for mvar_id in collect_mvars_of(&e) {
        let Some(decl) = crate::data::vocab::metavar_context::find_decl_q(&mctx, &mvar_id)
            .get()
            .cloned()
        else {
            continue;
        };
        if decl.depth() != mctx.depth() {
            continue;
        }
        let Some(d) = m.mctx().d_assignment().find(&mvar_id).cloned() else {
            continue;
        };
        let pending = d.mvar_id_pending().clone();
        let Some(val) = m.get_expr_mvar_assignment(&pending) else {
            continue;
        };
        let pending_decl = m.get_mvar_decl(&pending)?;
        let val = crate::grind::handles::instantiate_mvars(m, val);
        let val = resolve_delayed_go(m, val)?;
        let lam = crate::data::vocab::local_context::binding_entries::mk_lambda(
            pending_decl.lctx().clone(),
            d.fvars(),
            &val,
            true,
            false,
        );
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), lam)?;
    }
    Ok(crate::grind::handles::instantiate_mvars(m, e))
}

/// `resolveDelayedMVarAssignments e` (private): `e` with the delayed assignments at the current
/// depth resolved (`withProtectedMCtx`'s proof), an unresolved one at that depth an error.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Main.0.Lean.Meta.Grind.resolveDelayedMVarAssignments",
    boxed
)]
=======
/// `resolveDelayedMVarAssignments.go e` (private): every delayed assignment at the current depth
/// whose pending metavariable is assigned turned into an assignment (its value resolved first),
/// then `e` instantiated.
fn resolve_delayed_go(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::metavar_context::{
        DelayedMetavarAssignmentApi, MetavarContextApi, MetavarDeclApi,
    };
    use slean_rt::containers::PersistentHashMapExt;
    let mctx = m.mctx();
    for mvar_id in collect_mvars_of(&e) {
        let Some(decl) = crate::data::vocab::metavar_context::find_decl_q(&mctx, &mvar_id)
            .get()
            .cloned()
        else {
            continue;
        };
        if decl.depth() != mctx.depth() {
            continue;
        }
        let Some(d) = m.mctx().d_assignment().find(&mvar_id).cloned() else {
            continue;
        };
        let pending = d.mvar_id_pending().clone();
        let Some(val) = m.get_expr_mvar_assignment(&pending) else {
            continue;
        };
        let pending_decl = m.get_mvar_decl(&pending)?;
        let val = crate::grind::handles::instantiate_mvars(m, val);
        let val = resolve_delayed_go(m, val)?;
        let lam = crate::data::vocab::local_context::binding_entries::mk_lambda(
            pending_decl.lctx().clone(),
            d.fvars(),
            &val,
            true,
            false,
        );
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), lam)?;
    }
    Ok(crate::grind::handles::instantiate_mvars(m, e))
}

/// `resolveDelayedMVarAssignments e` (private): `e` with the delayed assignments at the current
/// depth resolved (`withProtectedMCtx`'s proof), an unresolved one at that depth an error.
>>>>>>> main
pub fn resolve_delayed_mvar_assignments(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::metavar_context::{MetavarContextApi, MetavarDeclApi};
    if !(e.has_expr_mvar() || e.has_level_mvar()) {
        return Ok(e);
    }
    let e = crate::grind::hoist::instantiate_mvars_resolving_delayed(m, e)?;
    let mctx = m.mctx();
    for mvar_id in collect_mvars_of(&e) {
        if let Some(decl) = crate::data::vocab::metavar_context::find_decl_q(&mctx, &mvar_id).get()
        {
            if decl.depth() == mctx.depth() {
                let msg = crate::m!(
                    "`grind` failed, proof contains unresolved internal metavariable ",
                    Expr::mvar(mvar_id.clone())
                );
                return crate::meta::synth_instance::throw_error(m, msg);
            }
        }
    }
    Ok(e)
}

crate::name! {
    CLS_DEBUG_PROOF = "grind.debug.proof",
    N_GRIND_AUX = "grind",
}

/// `withProtectedMCtx.finalize config val` (private): the proof, abstracted into an auxiliary
/// theorem (or definition, when not a proposition) when `config.abstractProof`.
pub fn with_protected_mctx_finalize(
    m: &mut MetaM<'_>,
    config: &lean_types::init::grind::config::Config,
    val: Expr,
) -> Res<Expr> {
    use lean_types::init::grind::config::ConfigApi;
    {
        let v = val.clone();
        crate::core::rt::trace::trace(m, CLS_DEBUG_PROOF.get(), || crate::m!(v))?;
    }
    let ty = crate::grind::meta_calls::infer_type(m, val.clone())?;
    if !config.abstract_proof() {
        return Ok(val);
    }
    if crate::grind::meta_calls::is_prop(m, ty.clone())? {
        crate::meta::closure::exports::mk_aux_theorem(
            m,
            ty,
            val,
            true,
            lean_types::Option::none(),
            true,
        )
    } else {
        // `mkAuxDeclName `grind` (its compiled `MetaM` specialization).
        let name = crate::meta::imports::mk_aux_decl_name(m, N_GRIND_AUX.get().clone())?;
        crate::meta::closure::exports::mk_aux_definition(m, name, ty, val, true, true, true)
    }
}
