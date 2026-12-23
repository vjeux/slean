//! Port of the first-order parts of Lean v4.34.1's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/Basic.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the normalizer's targets, contexts, the passes' caches (`takeACCache` and the
//! like, `dropFixpointCaches`), hypothesis rewriting (`Hyp.applySimpResult`/`applyDSimpResult`,
//! `mapSimpHyps`/`mapDSimpHyps`, and the cached runs of the rewrite and AC passes) and the pass
//! loop (`Pass.fixpointPipeline`).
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
    Hyp, HypApi, HypSource, HypSourceView, MatchKind, MatchKindView, PreProcessContext,
    PreProcessContextApi, PreProcessStateApi, Target, TargetView,
};
use lean_types::monad::{PreProcessM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ_MP = "Eq.mp",
    META_TACTIC_BV = "Meta.Tactic.bv",
}

// ----- Target, MatchKind, HypSource, PreProcessContext

/// `Target.mvarId target`.
pub fn target_mvar_id(t: &Target) -> lean_types::lean::expr::MVarId {
    match t.view() {
        TargetView::MvarIdTarget { mvar } => mvar.clone(),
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

/// `instToMessageDataHypSource.stripFlatten s`.
pub fn hyp_source_strip_flatten(s: &HypSource) -> HypSource {
    let mut s = s.clone();
    loop {
        let next = match s.view() {
            HypSourceView::AndFlattened { s: inner } => inner.clone(),
            _ => return s,
        };
        s = next;
    }
}

/// `instToMessageDataHypSource.go s`.
pub fn hyp_source_msg(s: &HypSource) -> MessageData {
    let c = MessageData::compose;
    match s.view() {
        HypSourceView::Lctx { fvar } => {
            c(of_str("assumption "), of_expr(&Expr::fvar(fvar.clone())))
        }
        HypSourceView::EnumDomain { n } => c(
            of_str("enum domain size lemma for "),
            crate::data::vocab::message::message_of_name(n.clone()),
        ),
        HypSourceView::StructureProjection { e } => {
            c(of_str("structure lemma projection: "), of_expr(e))
        }
        HypSourceView::AndFlattened { s } => c(
            of_str("and flattening from "),
            hyp_source_msg(&hyp_source_strip_flatten(s)),
        ),
        HypSourceView::Grind => of_str("grind state"),
        _ => unreachable!(),
    }
}

/// `TacticContext.preProcessContext ctx`: the context's configuration and restricted types.
pub fn tactic_context_pre_process_context(
    ctx: &lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
) -> PreProcessContext {
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
    PreProcessContext::mk(ctx.config().clone(), ctx.restricted_types().clone())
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
fn sym<'b, 'a>(m: &'b mut PreProcessM<'a>) -> &'b mut SymM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

fn empty_phash() -> Obj {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
    use slean_rt::containers::phash_map::PersistentHashMapExt;
    // `{}`: the value type does not change the empty map.
    <PersistentHashMap<ExprPtr, Expr> as PersistentHashMapExt<ExprPtr, Expr>>::empty().into_obj()
}

/// The passes' caches in `PreProcessState`: the rewrite pass's `Sym.Simp` and `Sym.DSimp` caches
/// and the AC pass's `Sym.Simp` cache.
#[derive(Clone, Copy)]
pub(crate) enum PassCache {
    RewriteSimp,
    RewriteDSimp,
    Ac,
}

/// `PreProcessM.takeRewriteSimpCache` (and `takeRewriteDSimpCache`, `takeACCache`): the cache,
/// left empty in the state.
pub(crate) fn take_cache(m: &mut PreProcessM<'_>, c: PassCache) -> Obj {
    let cache = m.with_state(|s| match c {
        PassCache::RewriteSimp => s.rewrite_simp_cache().clone(),
        PassCache::RewriteDSimp => s.rewrite_d_simp_cache().clone(),
        PassCache::Ac => s.ac_cache().clone(),
    });
    set_cache(m, c, empty_phash());
    cache
}

/// `PreProcessM.setRewriteSimpCache cache` (and `setRewriteDSimpCache`, `setACCache`).
pub(crate) fn set_cache(m: &mut PreProcessM<'_>, c: PassCache, cache: Obj) {
    m.state().update(|s| match c {
        PassCache::RewriteSimp => s.with_rewrite_simp_cache(cache),
        PassCache::RewriteDSimp => s.with_rewrite_d_simp_cache(cache),
        PassCache::Ac => s.with_ac_cache(cache),
    });
}

/// `PreProcessM.dropFixpointCaches`: the three caches dropped.
pub fn drop_fixpoint_caches(m: &mut PreProcessM<'_>) -> Res<()> {
    for c in [
        PassCache::RewriteSimp,
        PassCache::RewriteDSimp,
        PassCache::Ac,
    ] {
        set_cache(m, c, empty_phash());
    }
    Ok(())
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
        match crate::sym::simp::simp_m::simp(d, Expr::from_obj(caps[0].take())) {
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
        match crate::sym::d_simp::d_simp_m::dsimp(d, Expr::from_obj(caps[0].take())) {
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

/// `hyp` simplified with the pass cache `c`, the cache kept for the next call (the `simp` of
/// `bvAcNormalizePass` and of `rewriteRulesPass`).
pub(crate) fn simp_hyp_cached(
    m: &mut PreProcessM<'_>,
    c: PassCache,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: &lean_types::lean::meta::sym::simp::simp_m::Config,
    hyp: &Hyp,
) -> Res<Hyp> {
    use lean_types::lean::meta::sym::simp::simp_m::{State, StateApi};
    let state = State::mk(
        Nat::small(0),
        take_cache(m, c),
        empty_phash(),
        empty_phash(),
    );
    let (res, s) = run_simp(m, methods, config, state, hyp.r#type().clone())?;
    set_cache(m, c, s.persistent_cache().clone());
    hyp_apply_simp_result(sym(m), hyp, &res)
}

/// `hyp` dsimplified with the rewrite pass's cache, the cache kept for the next call
/// (`rewriteRulesPass.dsimp`).
pub(crate) fn dsimp_hyp_cached(
    m: &mut PreProcessM<'_>,
    methods: &lean_types::lean::meta::sym::d_simp::d_simp_m::Methods,
    config: &lean_types::lean::meta::sym::d_simp::d_simp_m::Config,
    hyp: &Hyp,
) -> Res<Hyp> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{State, StateApi};
    let state = State::mk(Nat::small(0), take_cache(m, PassCache::RewriteDSimp));
    let (res, s) = run_dsimp(m, methods, config, state, hyp.r#type().clone())?;
    set_cache(m, PassCache::RewriteDSimp, s.cache().clone());
    Ok(hyp_apply_dsimp_result(hyp, &res))
}

/// `PreProcessM.mapIdxHyps f` (inlined into its callers in compiled code): each hypothesis
/// rewritten; a `False` one closes the target (`(← getTargetMVarId).assign newHyp.value`).
pub(crate) fn map_hyps(
    m: &mut PreProcessM<'_>,
    mut f: impl FnMut(&mut PreProcessM<'_>, &Hyp) -> Res<Hyp>,
) -> Res<bool> {
    let hyps: LArray<Hyp> = m.with_state(|s| s.hypotheses().clone());
    let mut new_hyps: Vec<Hyp> = Vec::with_capacity(hyps.len());
    for hyp in hyps.iter() {
        let new_hyp = f(m, hyp)?;
        if crate::data::vocab::expr2::is_false(new_hyp.r#type().clone()) {
            let goal = target_mvar_id(&m.with_state(|s| s.target().clone()));
            crate::meta::imports::mvar_id_assign(
                sym(m).inner_mut(),
                goal,
                new_hyp.value().clone(),
            )?;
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
        let state = State::mk(Nat::small(0), std::mem::replace(&mut cache, empty_phash()));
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
        |m| match Closure::from_obj(run.clone()).into_call(m, Vec::new()) {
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
    drop_fixpoint_caches(m)?;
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

/// `instToMessageDataHypSource.go s`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource.go")]
pub fn entry_hyp_source_msg(s: HypSource) -> MessageData {
    hyp_source_msg(&s)
}

/// `instToMessageDataHypSource.stripFlatten s`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource.stripFlatten",
    boxed
)]
pub fn entry_hyp_source_strip_flatten(s: &HypSource) -> HypSource {
    hyp_source_strip_flatten(s)
}

/// `TacticContext.preProcessContext ctx`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.TacticContext.preProcessContext", boxed)]
pub fn entry_tactic_context_pre_process_context(
    ctx: &lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
) -> PreProcessContext {
    tactic_context_pre_process_context(ctx)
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

// ----- Grind goals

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

/// `PreProcessM.dropFixpointCaches`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM.dropFixpointCaches", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn entry_drop_fixpoint_caches(m: &mut PreProcessM<'_>) -> Res<()> {
    drop_fixpoint_caches(m)
}

// ----- Simprocs (`Sym.Simp.Simproc` values built by the passes' lemma sets)

/// A simproc closure applied to `e` in `SimpM`.
pub(crate) fn call_simproc(
    d: &mut lean_types::monad::SimpM<'_>,
    f: &Obj,
    e: Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    Closure::from_obj(f.clone())
        .into_call(d, vec![e.into_obj()])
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
            let discharge = caps[1].take();
            let e = Expr::from_obj(args.pop().expect("one argument"));
            crate::sym::simp::rewrite::entry_theorems_rewrite(
                d,
                lean_types::lean::meta::sym::simp::theorems::Theorems::cast_ref(&caps[0]),
                discharge,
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

    Theorems::mk(Value::from_obj(empty_phash()))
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
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    use slean_rt::containers::{HashMapExt, HashSetExt, PersistentHashMapExt};
    let phm = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty()
            .into_obj()
    };
    let type_analysis = TypeAnalysis::mk(
        HashSet::<Name>::empty(),
        HashSet::<Name>::empty(),
        Value::from_obj(
            lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::empty().into_obj(),
        ),
        HashSet::<Name>::empty(),
    );
    PreProcessState::mk(
        phm(),
        phm(),
        phm(),
        type_analysis,
        target,
        LArray::new(),
        false,
    )
}

// ---------------------------------------------------------------------------------------------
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
