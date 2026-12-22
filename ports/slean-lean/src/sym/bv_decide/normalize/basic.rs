//! Port of the first-order parts of Lean v4.37.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/Basic.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the normalizer's targets, modes, contexts, cache selectors, hypothesis rewriting
//! (`Hyp.applySimpResult`/`applyDSimpResult`, `PreProcessM.simpExpr`/`simpHyp`/`dsimpHyp`,
//! `mapSimpHyps`/`mapDSimpHyps`) and the pass loop (`Pass.fixpointPipeline`).
//!
//! The `@[inline]` accessors and the generic `mapIdxHyps`/`flatMapHyps` are inlined into their
//! compiled callers and stay Lean's; `SimpM.run`/`DSimpM.run` (fresh state cells) are called
//! compiled with the simp step as a Rust closure, and a pass's `run'` (a `PreProcessM Bool`
//! closure) is applied with `Closure::call`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;

use crate::core::rt::message::{MessageData, of_expr, of_str};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    DSimpCacheId, MatchKind, MatchKindView, Mode, ModeView, PreProcessContext,
    PreProcessContextApi, PreProcessStateApi, SimpCacheId, Target, TargetView,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi};
use lean_types::lean::meta::tactic::grind::bv_decide::types::{Caches, CachesApi};
use lean_types::lean_std::tactic::bv_decide::syntax::{BVDecideConfig, BVDecideConfigApi};
use lean_types::monad::{PreProcessM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ_MP = "Eq.mp",
    META_TACTIC_BV = "Meta.Tactic.bv",
}

// ----- Target, MatchKind, Mode, PreProcessContext

/// `Target.mvarId target`.
pub fn target_mvar_id(t: &Target) -> lean_types::lean::expr::MVarId {
    match t.view() {
        TargetView::HypTarget { mvar, .. } | TargetView::MvarIdTarget { mvar } => mvar.clone(),
        TargetView::GrindTarget { goal } => {
            use lean_types::lean::meta::tactic::grind::types::GoalApi;
            goal.mvar_id().clone()
        }
        TargetView::_Phantom(..) => unreachable!(),
    }
}

/// `MatchKind.getEnumInfo kind`.
pub fn match_kind_get_enum_info(k: &MatchKind) -> lean_types::lean::declaration::InductiveVal {
    match k.view() {
        MatchKindView::SimpleEnum { info, .. } | MatchKindView::EnumWithDefault { info, .. } => {
            info.clone()
        }
        MatchKindView::_Phantom(..) => unreachable!(),
    }
}

/// `Mode.isPush mode`.
pub fn mode_is_push(m: &Mode) -> bool {
    matches!(m.view(), ModeView::Push)
}

/// `Mode.restrictedTypes mode`.
pub fn mode_restricted_types(m: &Mode) -> lean_types::Option<LArray<Name>> {
    match m.view() {
        ModeView::Solve { restricted_types } => restricted_types.clone(),
        _ => lean_types::Option::none(),
    }
}

/// `Mode.adjustConfig mode config`: a push run's passes keep only context independent
/// information.
pub fn mode_adjust_config(m: &Mode, config: BVDecideConfig) -> BVDecideConfig {
    if mode_is_push(m) {
        config
            .with_enums(false)
            .with_fixed_int(false)
            .with_structures(false)
            .with_embedded_constraint_subst(false)
            .with_and_flattening(false)
            .with_epr(false)
    } else {
        config
    }
}

/// `PreProcessContext.new mode config keepCaches`.
pub fn pre_process_context_new(
    mode: &Mode,
    config: &BVDecideConfig,
    keep_caches: Option<bool>,
) -> PreProcessContext {
    let adjusted = mode_adjust_config(mode, config.clone());

    {
        let keep = keep_caches.unwrap_or_else(|| config.uf() || mode_is_push(mode));
        PreProcessContext::mk(adjusted, mode.clone(), keep)
    }
}

/// `TacticContext.preProcessContext ctx`: a solve run restricted to the context's types.
pub fn tactic_context_pre_process_context(
    ctx: &lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
) -> PreProcessContext {
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::ModeApi;
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
    let mode = Mode::solve(ctx.restricted_types().clone());
    pre_process_context_new(&mode, ctx.config(), None)
}

// ----- Cache selectors

/// `SimpCacheId.get id caches`.
pub fn simp_cache_get(id: SimpCacheId, caches: &Caches) -> Obj {
    match id {
        SimpCacheId::Rewrite => caches.rewrite_simp().clone(),
        SimpCacheId::Ac => caches.ac().clone(),
    }
}

/// `SimpCacheId.set id cache caches`.
pub fn simp_cache_set(id: SimpCacheId, cache: Obj, caches: Caches) -> Caches {
    match id {
        SimpCacheId::Rewrite => caches.with_rewrite_simp(cache),
        SimpCacheId::Ac => caches.with_ac(cache),
    }
}

/// `DSimpCacheId.get id caches`.
pub fn dsimp_cache_get(id: DSimpCacheId, caches: &Caches) -> Obj {
    match id {
        DSimpCacheId::Rewrite => caches.rewrite_d_simp().clone(),
        DSimpCacheId::Reduction => caches.reduction().clone(),
    }
}

/// `DSimpCacheId.set id cache caches`.
pub fn dsimp_cache_set(id: DSimpCacheId, cache: Obj, caches: Caches) -> Caches {
    match id {
        DSimpCacheId::Rewrite => caches.with_rewrite_d_simp(cache),
        DSimpCacheId::Reduction => caches.with_reduction(cache),
    }
}

// ----- Hypotheses

/// `Hyp.applySimpResult hyp result`: the hypothesis rewritten along `Eq.mp`.
pub fn hyp_apply_simp_result(
    s: &mut SymM<'_>,
    hyp: &Hyp,
    result: &lean_types::lean::meta::sym::simp::simp_m::Result,
) -> Res<Hyp> {
    use lean_types::lean::meta::sym::simp::simp_m::ResultView;
    match result.view() {
        ResultView::Rfl { .. } => Ok(hyp.clone()),
        ResultView::Step { e_prime, proof, .. } => {
            let u = crate::sym::infer_type::get_level(s, hyp.r#type().clone())?;
            let mp = Expr::r#const(
                EQ_MP.get().clone(),
                lean_types::List::cons(u, lean_types::List::nil()),
            );
            let proof2 = [hyp.r#type(), e_prime, proof, hyp.value()]
                .iter()
                .fold(mp, |f, a| Expr::app(f, (*a).clone()));
            Ok(hyp.clone().with_type(e_prime.clone()).with_value(proof2))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `Hyp.applyDSimpResult hyp result`.
pub fn hyp_apply_dsimp_result(
    hyp: &Hyp,
    result: &lean_types::lean::meta::sym::d_simp::d_simp_m::Result,
) -> Hyp {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::ResultView;
    // `Result.getResultExpr hyp.type result`.
    let ty = match result.view() {
        ResultView::Step { e_prime, .. } => e_prime.clone(),
        _ => hyp.r#type().clone(),
    };
    hyp.clone().with_type(ty)
}

// ----- PreProcessM: simplifying hypotheses, the pass loop

/// The `SymM` layer of a `PreProcessM` handle.
pub(crate) fn sym<'b, 'a>(m: &'b mut PreProcessM<'a>) -> &'b mut SymM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

fn empty_phash() -> Obj {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
    use slean_rt::containers::phash_map::PersistentHashMapExt;
    // `{}`: the value type does not change the empty map.
    <PersistentHashMap<ExprPtr, Expr> as PersistentHashMapExt<ExprPtr, Expr>>::empty().into_obj()
}

fn get_caches(m: &mut PreProcessM<'_>) -> Caches {
    m.with_state(|s| s.caches().clone())
}

fn set_caches(m: &mut PreProcessM<'_>, c: Caches) {
    m.state().update(|s| s.with_caches(c));
}

/// `SimpM.run (methods := methods) (config := config) (s := state) (Sym.Simp.simp ty)`, compiled
/// with the simp step as a Rust closure: the result and the final state.
pub(crate) fn run_simp(
    m: &mut PreProcessM<'_>,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: &lean_types::lean::meta::sym::simp::simp_m::Config,
    state: lean_types::lean::meta::sym::simp::simp_m::State,
    ty: Expr,
) -> Res<(
    lean_types::lean::meta::sym::simp::simp_m::Result,
    lean_types::lean::meta::sym::simp::simp_m::State,
)> {
    use lean_types::monad::SimpFamily;
    let x = Closure::from_monadic_fn_with::<SimpFamily>(vec![ty.into_obj()], 0, |d, caps, _| {
        match crate::sym::simp::simp_m::simp(d, Expr::from_obj(caps[0].clone())) {
            Ok(r) => Ok(r.into_obj()),
            Err(e) => Err(e.into_obj()),
        }
    });
    let p = crate::sym::simp::simp_m::entry_simp_m_run(
        sym(m),
        x.into_obj(),
        methods.clone(),
        config.clone(),
        state,
    )
    .map(
        lean_obj::retype::<
            _,
            lean_types::Prod<
                lean_types::lean::meta::sym::simp::simp_m::Result,
                lean_types::lean::meta::sym::simp::simp_m::State,
            >,
        >,
    )?;
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `DSimpM.run (methods := methods) (config := config) (s := state) (Sym.DSimp.dsimp ty)`.
fn run_dsimp(
    m: &mut PreProcessM<'_>,
    methods: &lean_types::lean::meta::sym::d_simp::d_simp_m::Methods,
    config: &lean_types::lean::meta::sym::d_simp::d_simp_m::Config,
    state: lean_types::lean::meta::sym::d_simp::d_simp_m::State,
    ty: Expr,
) -> Res<(
    lean_types::lean::meta::sym::d_simp::d_simp_m::Result,
    lean_types::lean::meta::sym::d_simp::d_simp_m::State,
)> {
    use lean_types::monad::DSimpFamily;
    let x = Closure::from_monadic_fn_with::<DSimpFamily>(vec![ty.into_obj()], 0, |d, caps, _| {
        match crate::sym::d_simp::d_simp_m::dsimp(d, Expr::from_obj(caps[0].clone())) {
            Ok(r) => Ok(r.into_obj()),
            Err(e) => Err(e.into_obj()),
        }
    });
    let p = crate::sym::d_simp::d_simp_m::entry_d_simp_m_run(
        sym(m),
        x.into_obj(),
        methods.clone(),
        config.clone(),
        state,
    )
    .map(
        lean_obj::retype::<
            _,
            lean_types::Prod<
                lean_types::lean::meta::sym::d_simp::d_simp_m::Result,
                lean_types::lean::meta::sym::d_simp::d_simp_m::State,
            >,
        >,
    )?;
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `PreProcessM.simpExpr cacheId methods config e`: `e` simplified with the cache `cacheId`
/// selects, the cache kept for the next call.
pub fn simp_expr(
    m: &mut PreProcessM<'_>,
    cache_id: SimpCacheId,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: &lean_types::lean::meta::sym::simp::simp_m::Config,
    e: Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    use lean_types::lean::meta::sym::simp::simp_m::{State, StateApi};
    let caches = get_caches(m);
    let state = State::mk(
        Nat::small(0),
        simp_cache_get(cache_id, &caches),
        empty_phash(),
        empty_phash(),
    );
    set_caches(m, simp_cache_set(cache_id, empty_phash(), caches));
    let (res, s) = run_simp(m, methods, config, state, e)?;
    let caches = get_caches(m);
    set_caches(
        m,
        simp_cache_set(cache_id, s.persistent_cache().clone(), caches),
    );
    Ok(res)
}

/// `PreProcessM.simpHyp cacheId methods config hyp`: `hyp`'s type through
/// [`simp_expr`].
pub fn simp_hyp(
    m: &mut PreProcessM<'_>,
    cache_id: SimpCacheId,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: &lean_types::lean::meta::sym::simp::simp_m::Config,
    hyp: &Hyp,
) -> Res<Hyp> {
    let res = simp_expr(m, cache_id, methods, config, hyp.r#type().clone())?;
    hyp_apply_simp_result(sym(m), hyp, &res)
}

/// `PreProcessM.dsimpHyp cacheId methods config hyp`.
pub fn dsimp_hyp(
    m: &mut PreProcessM<'_>,
    cache_id: DSimpCacheId,
    methods: &lean_types::lean::meta::sym::d_simp::d_simp_m::Methods,
    config: &lean_types::lean::meta::sym::d_simp::d_simp_m::Config,
    hyp: &Hyp,
) -> Res<Hyp> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{State, StateApi};
    let caches = get_caches(m);
    let state = State::mk(
        Nat::small(0),
        dsimp_cache_get(cache_id, &caches),
        empty_phash(),
    );
    set_caches(m, dsimp_cache_set(cache_id, empty_phash(), caches));
    let (res, s) = run_dsimp(m, methods, config, state, hyp.r#type().clone())?;
    let caches = get_caches(m);
    set_caches(m, dsimp_cache_set(cache_id, s.cache().clone(), caches));
    Ok(hyp_apply_dsimp_result(hyp, &res))
}

/// `PreProcessM.mapIdxHyps f` (inlined into its callers in compiled code): each hypothesis
/// rewritten; a `False` one closes the target.
pub(crate) fn map_hyps(
    m: &mut PreProcessM<'_>,
    mut f: impl FnMut(&mut PreProcessM<'_>, &Hyp) -> Res<Hyp>,
) -> Res<bool> {
    let hyps: LArray<Hyp> = m.with_state(|s| s.hypotheses().clone());
    let mut new_hyps: Vec<Hyp> = Vec::with_capacity(hyps.len());
    for hyp in hyps.iter() {
        let new_hyp = f(m, hyp)?;
        if crate::data::vocab::expr2::is_false(new_hyp.r#type().clone()) {
            close_target(m, new_hyp.value().clone())?;
            return Ok(true);
        }
        if !slean_leanobj::expr_eq::expr_eqv(hyp.r#type(), new_hyp.r#type()) {
            let (a, b) = (hyp.r#type().clone(), new_hyp.r#type().clone());
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                MessageData::compose(
                    MessageData::compose(of_expr(&a), of_str("  ==>  ")),
                    of_expr(&b),
                )
            })?;
            m.state().update(|s| s.with_did_change(true));
        }
        new_hyps.push(new_hyp);
    }
    let arr = LArray::from_vec(new_hyps);
    m.state().update(|s| s.with_hypotheses(arr));
    Ok(false)
}

/// `PreProcessM.mapSimpHyps methods config`: every hypothesis simplified, one `Sym.Simp.Cache`
/// threaded through them.
pub fn map_simp_hyps(
    m: &mut PreProcessM<'_>,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: &lean_types::lean::meta::sym::simp::simp_m::Config,
) -> Res<bool> {
    use lean_types::lean::meta::sym::simp::simp_m::{State, StateApi};
    let mut cache = empty_phash();
    map_hyps(m, |m, hyp| {
        let state = State::mk(
            Nat::small(0),
            std::mem::replace(&mut cache, empty_phash()),
            empty_phash(),
            empty_phash(),
        );
        let (res, s) = run_simp(m, methods, config, state, hyp.r#type().clone())?;
        cache = s.persistent_cache().clone();
        hyp_apply_simp_result(sym(m), hyp, &res)
    })
}

/// `PreProcessM.mapDSimpHyps methods config`.
pub fn map_dsimp_hyps(
    m: &mut PreProcessM<'_>,
    methods: &lean_types::lean::meta::sym::d_simp::d_simp_m::Methods,
    config: &lean_types::lean::meta::sym::d_simp::d_simp_m::Config,
) -> Res<bool> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{State, StateApi};
    let mut cache = empty_phash();
    map_hyps(m, |m, hyp| {
        let state = State::mk(
            Nat::small(0),
            std::mem::replace(&mut cache, empty_phash()),
            empty_phash(),
        );
        let (res, s) = run_dsimp(m, methods, config, state, hyp.r#type().clone())?;
        cache = s.cache().clone();
        Ok(hyp_apply_dsimp_result(hyp, &res))
    })
}

/// `pass.run`: the pass under a `Running pass: …` trace node; `true` when it closed the goal.
pub fn pass_run(
    m: &mut PreProcessM<'_>,
    pass: &lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass,
) -> Res<bool> {
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::PassApi;
    let name = pass.name().clone();
    let run = pass.run_prime().clone();
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV.get(),
        // `withTraceNode` over a `Bool`: ✅️ when the pass closed the goal, ❌️ otherwise.
        crate::core::rt::trace::bool_trace_result,
        |_, _| {
            Ok(MessageData::compose(
                of_str("Running pass: "),
                crate::data::vocab::message::message_of_name(name.clone()),
            ))
        },
        |m| match Closure::from_obj(run.clone()).call(m, Vec::new()) {
            Ok(o) => Ok(lean_types::Boxed::<bool>::from_obj(o).view()),
            Err(e) => Err(Exception::from_obj(e)),
        },
        true,
        "",
    )
}

/// `Pass.fixpointPipeline passes`: the passes run until one closes the goal or none changes it.
pub fn fixpoint_pipeline(
    m: &mut PreProcessM<'_>,
    passes: &lean_types::List<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass>,
) -> Res<bool> {
    let res = fixpoint_go(m, passes)?;
    drop_pass_caches(m)?;
    Ok(res)
}

/// `Pass.fixpointPipeline.go`.
fn fixpoint_go(
    m: &mut PreProcessM<'_>,
    passes: &lean_types::List<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass>,
) -> Res<bool> {
    loop {
        crate::env::core_m_ops::check_system(
            crate::core::rt::trace::MetaStack::meta_m_mut(m).inner_mut(),
            lean_obj::LString::new("bv_decide"),
        )?;
        m.state().update(|s| s.with_did_change(false));
        for pass in passes.iter() {
            if pass_run(m, pass)? {
                crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                    of_str("Fixpoint iteration solved the goal")
                })?;
                return Ok(true);
            }
        }
        if m.with_state(|s| s.did_change()) {
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                of_str("Rerunning pipeline")
            })?;
            continue;
        }
        crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
            of_str("Pipeline reached a fixpoint")
        })?;
        return Ok(false);
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `Target.mvarId target`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Target.mvarId", boxed)]
pub fn entry_target_mvar_id(t: &Target) -> lean_types::lean::expr::MVarId {
    target_mvar_id(t)
}

/// `MatchKind.getEnumInfo kind`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.MatchKind.getEnumInfo", boxed)]
pub fn entry_match_kind_get_enum_info(
    k: &MatchKind,
) -> lean_types::lean::declaration::InductiveVal {
    match_kind_get_enum_info(k)
}

/// `Mode.isPush mode`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Mode.isPush", boxed)]
pub fn entry_mode_is_push(m: &Mode) -> bool {
    mode_is_push(m)
}

/// `Mode.restrictedTypes mode`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Mode.restrictedTypes", boxed)]
pub fn entry_mode_restricted_types(m: &Mode) -> lean_types::Option<LArray<Name>> {
    mode_restricted_types(m)
}

/// `Mode.adjustConfig mode config`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Mode.adjustConfig", boxed)]
pub fn entry_mode_adjust_config(m: &Mode, config: BVDecideConfig) -> BVDecideConfig {
    mode_adjust_config(m, config)
}

/// `PreProcessContext.new mode config keepCaches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessContext.new", boxed)]
pub fn entry_pre_process_context_new(
    mode: Mode,
    config: BVDecideConfig,
    keep_caches: &lean_types::Option<lean_types::Boxed<bool>>,
) -> PreProcessContext {
    pre_process_context_new(&mode, &config, keep_caches.get().map(|b| b.view()))
}

/// `TacticContext.preProcessContext ctx`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.TacticContext.preProcessContext")]
pub fn entry_tactic_context_pre_process_context(
    ctx: lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
) -> PreProcessContext {
    tactic_context_pre_process_context(&ctx)
}

/// `SimpCacheId.get id caches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.SimpCacheId.get", boxed, repr(x0 = u8))]
pub fn entry_simp_cache_get(id: SimpCacheId, caches: &Caches) -> Obj {
    simp_cache_get(id, caches)
}

/// `SimpCacheId.set id cache caches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.SimpCacheId.set", boxed, repr(x0 = u8))]
pub fn entry_simp_cache_set(id: SimpCacheId, cache: Obj, caches: Caches) -> Caches {
    simp_cache_set(id, cache, caches)
}

/// `DSimpCacheId.get id caches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.DSimpCacheId.get", boxed, repr(x0 = u8))]
pub fn entry_dsimp_cache_get(id: DSimpCacheId, caches: &Caches) -> Obj {
    dsimp_cache_get(id, caches)
}

/// `DSimpCacheId.set id cache caches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.DSimpCacheId.set", boxed, repr(x0 = u8))]
pub fn entry_dsimp_cache_set(id: DSimpCacheId, cache: Obj, caches: Caches) -> Caches {
    dsimp_cache_set(id, cache, caches)
}

/// `Hyp.applySimpResult hyp result`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Hyp.applySimpResult", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_hyp_apply_simp_result(
    s: &mut SymM<'_>,
    hyp: Hyp,
    result: lean_types::lean::meta::sym::simp::simp_m::Result,
) -> Res<Hyp> {
    hyp_apply_simp_result(s, &hyp, &result)
}

/// `Hyp.applyDSimpResult hyp result`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Hyp.applyDSimpResult", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_hyp_apply_dsimp_result(
    _s: &mut SymM<'_>,
    hyp: Hyp,
    result: &lean_types::lean::meta::sym::d_simp::d_simp_m::Result,
) -> Res<Hyp> {
    Ok(hyp_apply_dsimp_result(&hyp, result))
}

/// `PreProcessM.simpExpr cacheId methods config e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.simpExpr", boxed, repr(x0 = u8), red_arg(x0, x1, x2, x3, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)]
pub fn entry_simp_expr(
    m: &mut PreProcessM<'_>,
    cache_id: SimpCacheId,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: lean_types::lean::meta::sym::simp::simp_m::Config,
    e: Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    simp_expr(m, cache_id, &methods, &config, e)
}

/// `PreProcessM.simpHyp cacheId methods config hyp`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.simpHyp", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed, repr(x0 = u8))]
pub fn entry_simp_hyp(
    m: &mut PreProcessM<'_>,
    cache_id: SimpCacheId,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: lean_types::lean::meta::sym::simp::simp_m::Config,
    hyp: Hyp,
) -> Res<Hyp> {
    simp_hyp(m, cache_id, &methods, &config, &hyp)
}

/// `PreProcessM.dsimpHyp cacheId methods config hyp`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.dsimpHyp", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed, repr(x0 = u8))]
pub fn entry_dsimp_hyp(
    m: &mut PreProcessM<'_>,
    cache_id: DSimpCacheId,
    methods: lean_types::lean::meta::sym::d_simp::d_simp_m::Methods,
    config: lean_types::lean::meta::sym::d_simp::d_simp_m::Config,
    hyp: Hyp,
) -> Res<Hyp> {
    dsimp_hyp(m, cache_id, &methods, &config, &hyp)
}

/// `PreProcessM.mapSimpHyps methods config`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.mapSimpHyps", boxed)]
pub fn entry_map_simp_hyps(
    m: &mut PreProcessM<'_>,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: lean_types::lean::meta::sym::simp::simp_m::Config,
) -> Res<bool> {
    map_simp_hyps(m, &methods, &config)
}

/// `PreProcessM.mapDSimpHyps methods config`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.mapDSimpHyps", boxed)]
pub fn entry_map_dsimp_hyps(
    m: &mut PreProcessM<'_>,
    methods: lean_types::lean::meta::sym::d_simp::d_simp_m::Methods,
    config: lean_types::lean::meta::sym::d_simp::d_simp_m::Config,
) -> Res<bool> {
    map_dsimp_hyps(m, &methods, &config)
}

/// `Pass.fixpointPipeline passes`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Pass.fixpointPipeline", boxed)]
pub fn entry_fixpoint_pipeline(
    m: &mut PreProcessM<'_>,
    passes: &lean_types::List<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass>,
) -> Res<bool> {
    fixpoint_pipeline(m, passes)
}

/// `mvarId.withContext x` in `PreProcessM`: `x` with the goal's local context and instances,
/// the `MetaM` context rebound under the grind and sym layers.
pub fn with_mvar_context<R>(
    m: &mut PreProcessM<'_>,
    g: &lean_types::lean::expr::MVarId,
    f: impl FnOnce(&mut PreProcessM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::imports::mvar_id_get_decl(sym(m).inner_mut(), g.clone())?;
    let meta_ctx = crate::core::rt::core_m::copy_of(sym(m).inner().ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    m.with_inner(
        |grind| grind.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx)))),
        f,
    )
}

/// `PreProcessM.addHyps hyps`: the hypotheses appended, each traced as learned.
pub fn add_hyps(m: &mut PreProcessM<'_>, hyps: Vec<Hyp>) -> Res<()> {
    for hyp in &hyps {
        let t = hyp.r#type().clone();
        crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
            crate::core::rt::message::MessageData::compose(
                crate::core::rt::message::of_str("Learned hypothesis: "),
                crate::core::rt::message::of_expr(&t),
            )
        })?;
    }
    let old: Vec<Hyp> = m.with_state(|s| s.hypotheses().iter().cloned().collect());
    let all = LArray::from_vec(old.into_iter().chain(hyps).collect());
    m.state().update(|s| s.with_hypotheses(all));
    Ok(())
}

/// `k` under the meta context `meta_ctx` (its local context and instances).
fn with_meta_context<R>(
    m: &mut PreProcessM<'_>,
    meta_ctx: &lean_types::lean::meta::basic::Context,
    k: impl FnOnce(&mut PreProcessM<'_>) -> Res<R>,
) -> Res<R> {
    m.with_inner(
        |grind| grind.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(meta_ctx)))),
        k,
    )
}

/// The meta context the telescope or local declarations opened in `MetaM` leave: its local
/// context and instances, for `k` to run under in `PreProcessM` (`map2MetaM`'s lifting).
fn meta_context_of(
    m: &mut PreProcessM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
) -> lean_types::lean::meta::basic::Context {
    use lean_types::lean::meta::basic::ContextApi;
    crate::core::rt::core_m::copy_of(sym(m).inner().ctx())
        .with_lctx(lctx)
        .with_local_instances(insts)
}

/// `forallBoundedTelescope type maxFVars? k` in `PreProcessM` (no annotation cleanup, no
/// `whnf` of the body): the binders (up to `maxFVars?`) opened as free variables, then `k`.
pub fn forall_bounded_telescope<R>(
    m: &mut PreProcessM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    k: impl FnOnce(&mut PreProcessM<'_>, &[Expr], Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::ContextApi;
    let (xs, body, lctx, insts) = sym(m).inner_mut().forall_telescope_reducing_aux(
        ty,
        max_fvars,
        false,
        false,
        |mm, xs, body| {
            Ok((
                xs.to_vec(),
                body,
                mm.ctx().lctx().clone(),
                mm.ctx().local_instances().clone(),
            ))
        },
    )?;
    let meta_ctx = meta_context_of(m, lctx, insts);
    with_meta_context(m, &meta_ctx, |m| k(m, &xs, body))
}

/// `withLocalDeclsDND decls k` in `PreProcessM`: the declarations (default binder info) opened as
/// free variables one after the other, then `k`.
pub fn with_local_decls_dnd<R>(
    m: &mut PreProcessM<'_>,
    decls: &[(Name, Expr)],
    k: impl FnOnce(&mut PreProcessM<'_>, &[Expr]) -> Res<R>,
) -> Res<R> {
    type Opened = (
        Vec<Expr>,
        lean_types::lean::local_context::LocalContext,
        lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    );
    fn open(
        mm: &mut lean_types::monad::MetaM<'_>,
        decls: &[(Name, Expr)],
        acc: Vec<Expr>,
    ) -> Res<Opened> {
        use crate::meta::basic::MetaOps;
        use lean_types::lean::meta::basic::ContextApi;
        if acc.len() < decls.len() {
            let (n, ty) = decls[acc.len()].clone();
            mm.with_local_decl(
                n,
                lean_types::lean::expr::BinderInfo::Default,
                ty,
                move |mm, x| {
                    let mut acc = acc;
                    acc.push(x);
                    open(mm, decls, acc)
                },
            )
        } else {
            Ok((
                acc,
                mm.ctx().lctx().clone(),
                mm.ctx().local_instances().clone(),
            ))
        }
    }
    let (xs, lctx, insts) = open(sym(m).inner_mut(), decls, Vec::new())?;
    let meta_ctx = meta_context_of(m, lctx, insts);
    with_meta_context(m, &meta_ctx, |m| k(m, &xs))
}

/// `PreProcessM.flatMapHyps f`: every hypothesis replaced by the ones `f` returns, with a trace
/// line per change.
pub fn flat_map_hyps(
    m: &mut PreProcessM<'_>,
    mut f: impl FnMut(&mut PreProcessM<'_>, &Hyp) -> Res<Vec<Hyp>>,
) -> Res<()> {
    let hyps: LArray<Hyp> = m.with_state(|s| s.hypotheses().clone());
    m.state()
        .update(|s| s.with_hypotheses(LArray::from_vec(Vec::new())));
    let mut out: Vec<Hyp> = Vec::with_capacity(hyps.len());
    for hyp in hyps.iter() {
        let res = f(m, hyp)?;
        let trace_change = |m: &mut PreProcessM<'_>, new_hyp: &Hyp| -> Res<()> {
            let (a, b) = (hyp.r#type().clone(), new_hyp.r#type().clone());
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                MessageData::compose(
                    MessageData::compose(of_expr(&a), of_str("  ==>  ")),
                    of_expr(&b),
                )
            })
        };
        if res.len() == 1 {
            if !slean_leanobj::expr_eq::expr_eqv(res[0].r#type(), hyp.r#type()) {
                trace_change(m, &res[0])?;
                m.state().update(|s| s.with_did_change(true));
            }
        } else {
            for new_hyp in &res {
                trace_change(m, new_hyp)?;
            }
            m.state().update(|s| s.with_did_change(true));
        }
        out.extend(res);
    }
    let arr = LArray::from_vec(out);
    m.state().update(|s| s.with_hypotheses(arr));
    Ok(())
}

// ----- The target and the caches (`PreProcessM.closeTarget`, `PreProcessM.dropPassCaches`)

/// `GoalM.run goal x` (`Lean/Meta/Tactic/Grind/Types.lean`): `x` from the goal, under the goal's
/// local context and instances.
pub(crate) fn goal_m_run<R>(
    g: &mut lean_types::monad::GrindM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    x: impl FnOnce(&mut lean_types::monad::GoalM<'_>) -> Res<R>,
) -> Res<(R, lean_types::lean::meta::tactic::grind::types::Goal)> {
    use lean_obj::monad::{MonadHandle, StateLayer};
    use lean_types::lean::meta::basic::ContextApi;
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let mvar_id = goal.mvar_id().clone();
    let meta = g.inner_mut().inner_mut().inner_mut();
    let decl = crate::meta::imports::mvar_id_get_decl(meta, mvar_id)?;
    let meta_ctx = crate::core::rt::core_m::copy_of(meta.ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    let mut g2 = g.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx))));
    let (r, goal) = StateLayer::run(goal, g2.reborrow(), |sl| x(&mut sl.reborrow()));
    r.map(|a| (a, goal))
}

/// `PreProcessM.withGrindGoal x` (inlined into its callers): `x` on a grind target's goal, the
/// updated goal written back; `none` for an `MVarId` target.
pub(crate) fn with_grind_goal<R>(
    m: &mut PreProcessM<'_>,
    x: impl FnOnce(&mut lean_types::monad::GoalM<'_>) -> Res<R>,
) -> Res<Option<R>> {
    let target = m.with_state(|s| s.target().clone());
    let TargetView::GrindTarget { goal } = target.view() else {
        return Ok(None);
    };
    let (res, goal) = goal_m_run(m.inner_mut(), goal.clone(), x)?;
    let target = Target::grind_target(goal);
    m.state().update(|s| s.with_target(target));
    Ok(Some(res))
}

/// `PreProcessM.closeTarget falseProof`: the target closed with a proof of `False` (a grind goal
/// is also marked inconsistent).
pub fn close_target(m: &mut PreProcessM<'_>, false_proof: Expr) -> Res<()> {
    let target = m.with_state(|s| s.target().clone());
    match target.view() {
        TargetView::MvarIdTarget { mvar } | TargetView::HypTarget { mvar, .. } => {
            crate::grind::types_misc::mvar_id_assign_false_proof(
                sym(m).inner_mut(),
                mvar.clone(),
                false_proof,
            )?;
        }
        TargetView::GrindTarget { .. } => {
            with_grind_goal(m, move |g| {
                crate::grind::types_misc::close_goal(g, false_proof)
            })?;
        }
        TargetView::_Phantom(..) => unreachable!(),
    }
    Ok(())
}

/// `({} : Grind.BVDecide.Caches)`.
pub(crate) fn empty_caches() -> Caches {
    Caches::mk(empty_phash(), empty_phash(), empty_phash(), empty_phash())
}

/// `PreProcessM.dropPassCaches`: the passes' caches dropped, unless the context keeps them.
pub fn drop_pass_caches(m: &mut PreProcessM<'_>) -> Res<()> {
    let keep = m.ctx().keep_caches();
    if !keep {
        set_caches(m, empty_caches());
    }
    Ok(())
}

/// `PreProcessM.closeTarget`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.closeTarget", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_close_target(m: &mut PreProcessM<'_>, false_proof: Expr) -> Res<()> {
    close_target(m, false_proof)
}

/// `PreProcessM.dropPassCaches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.dropPassCaches", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn entry_drop_pass_caches(m: &mut PreProcessM<'_>) -> Res<()> {
    drop_pass_caches(m)
}

// ----- Simprocs (`Sym.Simp.Simproc` values built by the passes' lemma sets)

/// A simproc closure applied to `e` in `SimpM`.
pub(crate) fn call_simproc(
    d: &mut lean_types::monad::SimpM<'_>,
    f: &Obj,
    e: Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    Closure::from_obj(f.clone())
        .call(d, vec![e.into_obj()])
        .map(Value::from_obj)
        .map_err(Exception::from_obj)
}

/// `(f >> g) e₁` (`Simproc.andThen`): `g` on `f`'s result unless `f` is done, the steps chained
/// by `Eq.trans` and context dependence kept.
fn simproc_and_then_go(
    d: &mut lean_types::monad::SimpM<'_>,
    f: &Obj,
    g: &Obj,
    e1: Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    use lean_types::lean::meta::sym::simp::simp_m::ResultView;
    let r = call_simproc(d, f, e1.clone())?;
    match r.view() {
        ResultView::Step { done: true, .. } | ResultView::Rfl { done: true, .. } => Ok(r.clone()),
        ResultView::Rfl {
            done: false,
            context_dependent: cd1,
        } => {
            let r2 = call_simproc(d, g, e1)?;
            Ok(
                if cd1 && !crate::sym::simp::simp_m::result_is_context_dependent(&r2) {
                    crate::sym::simp::simp_m::result_with_context_dependent(r2)
                } else {
                    r2
                },
            )
        }
        ResultView::Step {
            e_prime: e2,
            proof: h1,
            done: false,
            context_dependent: cd1,
        } => {
            let (e2, h1) = (e2.clone(), h1.clone());
            let r2 = call_simproc(d, g, e2.clone())?;
            crate::sym::simp::result::mk_eq_trans_result(
                d.inner_mut().inner_mut(),
                &e1,
                e2,
                h1,
                &r2,
                cd1,
            )
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `f >> g` on simprocs.
pub(crate) fn simproc_and_then(f: Obj, g: Obj) -> Obj {
    Closure::from_monadic_fn_with::<lean_types::monad::SimpFamily>(
        vec![f, g],
        1,
        |d, caps, mut args| {
            let e1 = Expr::from_obj(args.pop().expect("one argument"));
            simproc_and_then_go(d, &caps[0], &caps[1], e1)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    )
    .into_obj()
}

lean_obj::import! {
    /// `Sym.Simp.dischargeNone` as a closure.
    pap fn discharge_none_pap() -> Closure = "l_Lean_Meta_Sym_Simp_dischargeNone___boxed" / 11;
}

/// `thms.rewrite` (with `dischargeNone`) as a simproc.
pub(crate) fn theorems_rewrite_simproc(
    thms: lean_types::lean::meta::sym::simp::theorems::Theorems,
) -> Obj {
    Closure::from_monadic_fn_with::<lean_types::monad::SimpFamily>(
        vec![thms.into_obj(), discharge_none_pap().into_obj()],
        1,
        |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            crate::sym::simp::rewrite::entry_theorems_rewrite(
                d,
                lean_types::lean::meta::sym::simp::theorems::Theorems::cast_ref(&caps[0]),
                caps[1].clone(),
                e,
            )
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    )
    .into_obj()
}

/// `({} : Sym.Simp.Theorems)`.
pub(crate) fn empty_theorems() -> lean_types::lean::meta::sym::simp::theorems::Theorems {
    use lean_types::lean::meta::sym::simp::theorems::{Theorems, TheoremsApi};

    Theorems::mk(
        Value::from_obj(empty_phash()),
        Value::from_obj(empty_phash()),
    )
}

/// `{ target }`: `PreProcessM.run`'s initial state (empty caches, type analysis and hypotheses).
pub fn initial_state(
    target: Target,
) -> lean_types::lean::meta::tactic::bv_decide::normalize::basic::PreProcessState {
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
        PreProcessState, PreProcessStateApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
        TypeAnalysis, TypeAnalysisApi,
    };
    use lean_types::lean::meta::tactic::grind::bv_decide::types::{Caches, CachesApi};
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    use slean_rt::containers::{HashMapExt, HashSetExt, PersistentHashMapExt};
    let phm = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty()
            .into_obj()
    };
    let caches = Caches::mk(
        Value::from_obj(phm()),
        Value::from_obj(phm()),
        Value::from_obj(phm()),
        Value::from_obj(phm()),
    );
    let type_analysis = TypeAnalysis::mk(
        HashSet::<Name>::empty(),
        HashSet::<Name>::empty(),
        Value::from_obj(
            lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::empty().into_obj(),
        ),
        HashSet::<Name>::empty(),
    );
    // `eprBvProblem := {}`
    let epr = <lean_types::lean::meta::tactic::bv_decide::epr::basic::EprBvProblem as lean_types::derive::Inhabited>::default_value();
    PreProcessState::mk(caches, type_analysis, target, LArray::new(), false, epr)
}

// ---------------------------------------------------------------------------------------------
<<<<<<< branch
// `withDoneResult`
||||||| base
// The instances of `HypSource` and `Hyp`, and `withDoneResult`

lean_obj::import! {
    /// `instToMessageDataHypSource.go`, as the instance holds it.
    pap fn hyp_source_go_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instToMessageDataHypSource_go" / 1;
    /// `instBEqHyp._lam_0`.
    pap fn beq_hyp_pap() -> Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqHyp___lam__0___boxed" / 2;
    /// `instHashableHyp._lam_0`.
    pap fn hashable_hyp_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instHashableHyp___lam__0___boxed" / 1;
    /// `instToMessageDataHyp._lam_0`.
    pap fn to_message_data_hyp_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instToMessageDataHyp___lam__0" / 1;
}

/// `instance : ToMessageData HypSource`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_to_message_data_hyp_source() -> Obj {
    hyp_source_go_pap().into_obj()
}

/// `instBEqHyp._lam_0`: hypotheses are equal when their types are.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp._lam_0", boxed)]
pub fn beq_hyp(lhs: &Obj, rhs: &Obj) -> u8 {
    let (lhs, rhs) = (Hyp::cast_ref(lhs), Hyp::cast_ref(rhs));
    slean_leanobj::expr_eq::expr_eqv(lhs.r#type(), rhs.r#type()) as u8
}

/// `instance : BEq Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_beq_hyp() -> Obj {
    beq_hyp_pap().into_obj()
}

/// `instHashableHyp._lam_0`: the type's hash.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp._lam_0", boxed)]
pub fn hash_hyp(hyp: &Obj) -> u64 {
    let hyp = Hyp::cast_ref(hyp);
    crate::data::vocab::expr::hash(hyp.r#type())
}

/// `instance : Hashable Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_hashable_hyp() -> Obj {
    hashable_hyp_pap().into_obj()
}

/// `instToMessageDataHyp._lam_0`: the type.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHyp._lam_0")]
pub fn to_message_data_hyp(hyp: Obj) -> MessageData {
    of_expr(Hyp::from_obj(hyp).r#type())
}

/// `instance : ToMessageData Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_to_message_data_hyp() -> Obj {
    to_message_data_hyp_pap().into_obj()
}
=======
// The instances of `HypSource` and `Hyp`, and `withDoneResult`

lean_obj::import! {
    /// `instToMessageDataHypSource.go`, as the instance holds it.
    pap fn hyp_source_go_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instToMessageDataHypSource_go" / 1;
    /// `instBEqHyp._lam_0`.
    pap fn beq_hyp_pap() -> Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqHyp___lam__0___boxed" / 2;
    /// `instHashableHyp._lam_0`.
    pap fn hashable_hyp_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instHashableHyp___lam__0___boxed" / 1;
    /// `instToMessageDataHyp._lam_0`.
    pap fn to_message_data_hyp_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instToMessageDataHyp___lam__0" / 1;
}

/// `instance : ToMessageData HypSource`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_to_message_data_hyp_source() -> Obj {
    hyp_source_go_pap().into_obj()
}

/// `instBEqHyp._lam_0`: hypotheses are equal when their types are.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp._lam_0", boxed, slot)]
pub fn beq_hyp(lhs: &Obj, rhs: &Obj) -> u8 {
    let (lhs, rhs) = (Hyp::cast_ref(lhs), Hyp::cast_ref(rhs));
    slean_leanobj::expr_eq::expr_eqv(lhs.r#type(), rhs.r#type()) as u8
}

/// `instance : BEq Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_beq_hyp() -> Obj {
    beq_hyp_pap().into_obj()
}

/// `instHashableHyp._lam_0`: the type's hash.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp._lam_0",
    boxed,
    slot
)]
pub fn hash_hyp(hyp: &Obj) -> u64 {
    let hyp = Hyp::cast_ref(hyp);
    crate::data::vocab::expr::hash(hyp.r#type())
}

/// `instance : Hashable Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_hashable_hyp() -> Obj {
    hashable_hyp_pap().into_obj()
}

/// `instToMessageDataHyp._lam_0`: the type.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHyp._lam_0")]
pub fn to_message_data_hyp(hyp: Obj) -> MessageData {
    of_expr(Hyp::from_obj(hyp).r#type())
}

/// `instance : ToMessageData Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Basic"
)]
pub fn inst_to_message_data_hyp() -> Obj {
    to_message_data_hyp_pap().into_obj()
}
>>>>>>> main

/// `withDoneResult x`: `x`'s result marked done (the monadic part, running `x`, is the caller's).
pub fn with_done_result(
    r: lean_types::lean::meta::sym::simp::simp_m::Result,
) -> lean_types::lean::meta::sym::simp::simp_m::Result {
    use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi, ResultView};
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => R::rfl(true, context_dependent),
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => R::step(e_prime.clone(), proof.clone(), true, context_dependent),
        ResultView::_Phantom(n, _) => match n {},
    }
}
