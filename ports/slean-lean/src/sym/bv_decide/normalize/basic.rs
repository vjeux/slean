//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/Basic.lean` (Copyright (c)
//! 2025 Lean FRO, LLC, Apache 2.0): the preprocessing pipeline framework of `bv_normalize`.
//! `PreProcessM := ReaderT BVDecideConfig (StateRefT PreProcessState MetaM)`: its accessors (the
//! configuration, the rewrite and AC normal form caches, the type analysis), `PreProcessM.run`,
//! and the passes (`Pass.run`, `Pass.fixpointPipeline`).
//!
//! A pass's `run'` is a `MVarId → PreProcessM (Option MVarId)` closure, applied with
//! `Closure::call`; [`mk_pass`] builds a `Pass` over a ported `run'`.

use lean_obj::closure::Closure;
use lean_obj::monad::MonadHandle;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{FVarId, MVarId};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    MatchKind, Pass, PassApi, PreProcessState, PreProcessStateApi, TypeAnalysis, TypeAnalysisApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig;
use lean_types::monad::{MetaM, PreProcessM};
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, HashSetExt};

use crate::core::rt::message::{MessageData, of_name, of_str};

pub type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

// ----- PreProcessM

/// The `MetaM` layer of a `PreProcessM` handle.
pub fn meta<'b, 'a>(m: &'b mut PreProcessM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut()
}

/// `PreProcessM.getConfig`.
pub fn get_config(m: &PreProcessM<'_>) -> BVDecideConfig {
    m.ctx().clone()
}

/// `PreProcessM.checkRewritten fvar`.
pub fn check_rewritten(m: &PreProcessM<'_>, fvar: &FVarId) -> bool {
    m.with_state(|s| s.rewrite_cache().contains(fvar))
}

/// `PreProcessM.checkAcNf fvar`.
pub fn check_ac_nf(m: &PreProcessM<'_>, fvar: &FVarId) -> bool {
    m.with_state(|s| s.ac_nf_cache().contains(fvar))
}

/// `PreProcessM.rewriteFinished fvar`.
pub fn rewrite_finished(m: &mut PreProcessM<'_>, fvar: FVarId) {
    m.state().update(|s| {
        let c = s.rewrite_cache().clone().insert(fvar);
        s.with_rewrite_cache(c)
    });
}

/// `PreProcessM.acNfFinished fvar`.
pub fn ac_nf_finished(m: &mut PreProcessM<'_>, fvar: FVarId) {
    m.state().update(|s| {
        let c = s.ac_nf_cache().clone().insert(fvar);
        s.with_ac_nf_cache(c)
    });
}

/// `PreProcessM.getTypeAnalysis`.
pub fn get_type_analysis(m: &PreProcessM<'_>) -> TypeAnalysis {
    m.with_state(|s| s.type_analysis().clone())
}

/// `PreProcessM.lookupInterestingStructure n`: `some false` for a type known uninteresting,
/// `some true` for an interesting structure, `none` when the analysis has not seen it.
pub fn lookup_interesting_structure(m: &PreProcessM<'_>, n: &Name) -> Option<bool> {
    m.with_state(|s| {
        let a = s.type_analysis();
        if a.uninteresting().contains(n) {
            Some(false)
        } else if a.interesting_structures().contains(n) {
            Some(true)
        } else {
            None
        }
    })
}

/// `PreProcessM.modifyTypeAnalysis f`.
pub fn modify_type_analysis(m: &mut PreProcessM<'_>, f: impl FnOnce(TypeAnalysis) -> TypeAnalysis) {
    m.state().update(|s| {
        let a = f(s.type_analysis().clone());
        s.with_type_analysis(a)
    });
}

/// `PreProcessM.markInterestingStructure n`.
pub fn mark_interesting_structure(m: &mut PreProcessM<'_>, n: Name) {
    modify_type_analysis(m, |a| {
        let set = a.interesting_structures().clone().insert(n);
        a.with_interesting_structures(set)
    });
}

/// `PreProcessM.markInterestingEnum n`.
pub fn mark_interesting_enum(m: &mut PreProcessM<'_>, n: Name) {
    modify_type_analysis(m, |a| {
        let set = a.interesting_enums().clone().insert(n);
        a.with_interesting_enums(set)
    });
}

/// `PreProcessM.markInterestingMatcher n k`.
pub fn mark_interesting_matcher(m: &mut PreProcessM<'_>, n: Name, k: MatchKind) {
    modify_type_analysis(m, |a| {
        let map = a.interesting_matchers().clone().insert(n, k);
        a.with_interesting_matchers(map)
    });
}

/// `PreProcessM.markUninterestingConst n`.
pub fn mark_uninteresting_const(m: &mut PreProcessM<'_>, n: Name) {
    modify_type_analysis(m, |a| {
        let set = a.uninteresting().clone().insert(n);
        a.with_uninteresting(set)
    });
}

/// `{}` : `TypeAnalysis`.
fn empty_type_analysis() -> TypeAnalysis {
    TypeAnalysis::mk(
        HashSet::<Name>::empty(),
        HashSet::<Name>::empty(),
        HashMap::<Name, MatchKind>::empty(),
        HashSet::<Name>::empty(),
    )
}

/// `PreProcessM.run cfg goal x`: `x` over `cfg` and caches sized for the goal's propositions
/// (`emptyWithCapacity hyps.size`), its final state dropped.
pub fn run<R>(
    m: &mut MetaM<'_>,
    cfg: &BVDecideConfig,
    goal: &MVarId,
    x: impl FnOnce(&mut PreProcessM<'_>) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let hyps = m.with_mvar_context(goal, crate::meta::tactic_util::get_prop_hyps)?;
    let cache = HashSet::<FVarId>::with_capacity(hyps.len());
    let init = PreProcessState::mk(cache.clone(), cache, empty_type_analysis());
    let (r, _) = lean_obj::monad::Layer::run(cfg, init, m.reborrow(), |p| x(&mut p.reborrow()));
    r
}

/// `mvarId.withContext x` in `PreProcessM`: `x` with the goal's local context and local
/// instances (the `MetaM` context rebound under this layer).
pub fn with_mvar_context<R>(
    m: &mut PreProcessM<'_>,
    g: &MVarId,
    x: impl FnOnce(&mut PreProcessM<'_>) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::ContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = m.inner_mut().get_mvar_decl(g)?;
    let meta_ctx = crate::core::rt::core_m::copy_of(m.inner().ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    m.with_inner(|meta| meta.rebind(&meta_ctx), |p| x(&mut p.reborrow()))
}

// ----- Passes

/// `{ name := `name, run' }`: a pass whose `run'` is `run` (a closure over a ported pass body,
/// as the compiled pass constants hold it).
pub fn mk_pass(name: &str, run: Closure) -> Pass {
    Pass::mk(
        Name::str(Name::anonymous(), lean_obj::LString::new(name)),
        run.into_obj(),
    )
}

/// `pass.run' goal`.
fn call_run_prime(m: &mut PreProcessM<'_>, run: &Obj, goal: MVarId) -> Res<Option<MVarId>> {
    Closure::cast_ref(run)
        .call(m, vec![goal.into_obj()])
        .map(|o| lean_types::Option::<MVarId>::from_obj(o).get().cloned())
        .map_err(Exception::from_obj)
}

/// `Pass.run._lam_0`: `m!"Running pass: {pass.name} on\n{goal}"`.
fn running_pass_msg(name: Name, goal: MVarId) -> MessageData {
    MessageData::compose(
        MessageData::compose(
            MessageData::compose(of_str("Running pass: "), of_name(&name)),
            of_str(" on\n"),
        ),
        MessageData::of_goal(goal),
    )
}

/// `pass.run goal`: `pass.run' goal` under a `Running pass: …` trace node; `none` when the pass
/// closed the goal.
pub fn pass_run(m: &mut PreProcessM<'_>, pass: &Pass, goal: MVarId) -> Res<Option<MVarId>> {
    let (name, run) = (pass.name().clone(), pass.run_prime().clone());
    let g = goal.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV.get(),
        crate::core::rt::trace::option_trace_result,
        |_, _| Ok(running_pass_msg(name, g)),
        |m| call_run_prime(m, &run, goal),
        true,
        "",
    )
}

/// `Pass.fixpointPipeline passes goal`: the passes run in turn until one closes the goal
/// (`none`) or a round leaves it unchanged.
pub fn fixpoint_pipeline(
    m: &mut PreProcessM<'_>,
    passes: &lean_types::List<Pass>,
    goal: MVarId,
) -> Res<Option<MVarId>> {
    let mut goal = goal;
    loop {
        crate::env::core_m_ops::check_system(
            meta(m).inner_mut(),
            lean_obj::LString::new("bv_decide"),
        )?;
        let mut new_goal = goal.clone();
        for pass in passes.iter() {
            match pass_run(m, pass, new_goal.clone())? {
                Some(next) => new_goal = next,
                None => {
                    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                        of_str("Fixpoint iteration solved the goal")
                    })?;
                    return Ok(None);
                }
            }
        }
        if goal.name() != new_goal.name() {
            let g = new_goal.clone();
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                MessageData::compose(of_str("Rerunning pipeline on:\n"), MessageData::of_goal(g))
            })?;
            goal = new_goal;
        } else {
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                of_str("Pipeline reached a fixpoint")
            })?;
            return Ok(Some(new_goal));
        }
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `PreProcessM.getConfig`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.getConfig", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_get_config(m: &mut PreProcessM<'_>) -> Res<BVDecideConfig> {
    Ok(get_config(m))
}

/// `PreProcessM.checkRewritten fvar`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.checkRewritten", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_check_rewritten(m: &mut PreProcessM<'_>, fvar: FVarId) -> Res<bool> {
    Ok(check_rewritten(m, &fvar))
}

/// `PreProcessM.checkAcNf fvar`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.checkAcNf", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_check_ac_nf(m: &mut PreProcessM<'_>, fvar: FVarId) -> Res<bool> {
    Ok(check_ac_nf(m, &fvar))
}

/// `PreProcessM.rewriteFinished fvar`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.rewriteFinished", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_rewrite_finished(m: &mut PreProcessM<'_>, fvar: FVarId) -> Res<()> {
    rewrite_finished(m, fvar);
    Ok(())
}

/// `PreProcessM.acNfFinished fvar`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.acNfFinished", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_ac_nf_finished(m: &mut PreProcessM<'_>, fvar: FVarId) -> Res<()> {
    ac_nf_finished(m, fvar);
    Ok(())
}

/// `PreProcessM.getTypeAnalysis`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.getTypeAnalysis", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn entry_get_type_analysis(m: &mut PreProcessM<'_>) -> Res<TypeAnalysis> {
    Ok(get_type_analysis(m))
}

/// `PreProcessM.lookupInterestingStructure n`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.lookupInterestingStructure", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_lookup_interesting_structure(
    m: &mut PreProcessM<'_>,
    n: Name,
) -> Res<lean_types::Option<lean_types::Boxed<bool>>> {
    Ok(lean_types::Option::from_option(
        lookup_interesting_structure(m, &n).map(lean_types::Boxed::new),
    ))
}

/// `PreProcessM.modifyTypeAnalysis f`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.modifyTypeAnalysis", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_modify_type_analysis(m: &mut PreProcessM<'_>, f: Obj) -> Res<()> {
    modify_type_analysis(m, |a| {
        TypeAnalysis::from_obj(Closure::cast_ref(&f).apply(vec![a.into_obj()]))
    });
    Ok(())
}

/// `PreProcessM.markInterestingStructure n`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.markInterestingStructure", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_mark_interesting_structure(m: &mut PreProcessM<'_>, n: Name) -> Res<()> {
    mark_interesting_structure(m, n);
    Ok(())
}

/// `PreProcessM.markInterestingEnum n`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.markInterestingEnum", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_mark_interesting_enum(m: &mut PreProcessM<'_>, n: Name) -> Res<()> {
    mark_interesting_enum(m, n);
    Ok(())
}

/// `PreProcessM.markInterestingMatcher n k`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.markInterestingMatcher", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
pub fn entry_mark_interesting_matcher(m: &mut PreProcessM<'_>, n: Name, k: MatchKind) -> Res<()> {
    mark_interesting_matcher(m, n, k);
    Ok(())
}

/// `PreProcessM.markUninterestingConst n`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.markUninterestingConst", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_mark_uninteresting_const(m: &mut PreProcessM<'_>, n: Name) -> Res<()> {
    mark_uninteresting_const(m, n);
    Ok(())
}

/// `PreProcessM.run cfg goal x`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_run(m: &mut MetaM<'_>, cfg: BVDecideConfig, goal: MVarId, x: Obj) -> Res<Obj> {
    run(m, &cfg, &goal, |p| {
        Closure::cast_ref(&x)
            .call(p, vec![])
            .map_err(Exception::from_obj)
    })
}

/// `Pass.run._lam_0 name goal _`: the pass's trace node message.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.Pass.run._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_pass_run_lam_0(
    _m: &mut PreProcessM<'_>,
    name: Name,
    goal: MVarId,
    _res: &Obj,
) -> Res<MessageData> {
    Ok(running_pass_msg(name, goal))
}

/// `pass.run goal`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Pass.run", boxed)]
pub fn entry_pass_run(
    m: &mut PreProcessM<'_>,
    pass: Pass,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    pass_run(m, &pass, goal).map(lean_types::Option::from_option)
}

/// `Pass.fixpointPipeline passes goal`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Pass.fixpointPipeline", boxed)]
pub fn entry_fixpoint_pipeline(
    m: &mut PreProcessM<'_>,
    passes: &lean_types::List<Pass>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    fixpoint_pipeline(m, passes, goal).map(lean_types::Option::from_option)
}
