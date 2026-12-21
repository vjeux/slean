//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Simp.lean`, the preprocessing pipeline:
//! `preprocessImpl` (Lean's `lean_grind_preprocess`), `preprocessLight`, `pushNewFact'` and
//! `pushNewFact`, the normalizer dispatch (`isLegacyNormalizer`, `simpCore`, `dsimpCore`) and the
//! legacy normalizers (`legacySimpCore`, `legacyDSimpCore`, under `profileitM`) and the `Sym` ones
//! (`symNorm`, `symSimpCore`, `symDSimpCore`, on slean-sym's `SimpM.run`/`DSimpM.run`).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::goal_types::push_new_fact_core;
use crate::grind::handles::{Res, core, grind, instantiate_mvars, meta, sym, trace, trace_goal};
use crate::m;
use crate::meta::arena::simp_native::preprocess_host::{self, Pass};
use crate::name;
use lean_obj::Nat;
use lean_types::List;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::monad::{CoreM, GoalM, GrindM};
use lean_types::prelude::*;

name! {
    CLS_SIMP = "grind.simp",
    CLS_DEBUG_PUSH_NEW_FACT = "grind.debug.pushNewFact",
    EQ_MP = "Eq.mp",
}

/// `isLegacyNormalizer`: the `backward.grind.normalizer` option (default `true`).
#[lean_obj::lean_export("Lean.Meta.Grind.isLegacyNormalizer", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn is_legacy_normalizer(m: &mut CoreM<'_>) -> Res<bool> {
    let opts = crate::core::rt::core_m::CoreOps::options(m);
    Ok(crate::core::rt::options::get_bool(
        &opts,
        OPT_BACKWARD_GRIND_NORMALIZER.get(),
        true,
    ))
}

/// `simpCore e`: the legacy or the `Sym` normalizer.
#[lean_obj::lean_export("Lean.Meta.Grind.simpCore", boxed)]
pub fn simp_core(m: &mut GrindM<'_>, e: Expr) -> Res<SimpResult> {
    {
        let legacy = is_legacy_normalizer(m.inner_mut().inner_mut().inner_mut().inner_mut())?;
        if legacy {
            legacy_simp_core(m, e)
        } else {
            sym_simp_core(m, e)
        }
    }
}

/// `dsimpCore e`.
#[lean_obj::lean_export("Lean.Meta.Grind.dsimpCore", boxed)]
pub fn dsimp_core(m: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    {
        let legacy = is_legacy_normalizer(m.inner_mut().inner_mut().inner_mut().inner_mut())?;
        if legacy {
            legacy_d_simp_core(m, e)
        } else {
            sym_d_simp_core(m, e)
        }
    }
}

/// `preprocessImpl e` (`lean_grind_preprocess`): `e` normalized, its auxiliary markers and
/// annotations erased or folded, canonicalized and shared, with the proof of the rewrite. Its
/// definitional passes, `Sym.unfoldReducible` to `Sym.normalizeLevels`, are native (spec 027
/// FR45): in the native question of the legacy normalizer's `simp` call, else (the `Sym`
/// normalizer's; a trace option or the profiler, which see the order of their effects) in one of
/// their own.
#[lean_obj::lean_export("Lean.Meta.Grind.preprocessImpl", symbol = "lean_grind_preprocess", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn preprocess_impl(g: &mut GoalM<'_>, e: Expr) -> Res<SimpResult> {
    let e = instantiate_mvars(meta(g), e);
    let (r, e2, flags) = native_passes(g, &e)?;
    use slean_meta_arena::grind::preprocess::{FLAG_PRE_MATCH_COND, FLAG_SIMP_MATCH_DISCRS};
    let (e2, r) = if flags & FLAG_SIMP_MATCH_DISCRS != 0 {
        let r2 = crate::grind::match_discr_only::erase_simp_match_discrs_only(meta(g), e2)?;
        let r = crate::simp::types::exports::result_mk_eq_trans(meta(g), r, r2.clone())?;
        (r2.expr().clone(), r)
    } else {
        (e2, r)
    };
    let (e2, r) = if flags & FLAG_PRE_MATCH_COND != 0 {
        let r2 = crate::grind::util::replace_pre_match_cond(meta(g), e2)?;
        let r = crate::simp::types::exports::result_mk_eq_trans(meta(g), r, r2.clone())?;
        (r2.expr().clone(), r)
    } else {
        (e2, r)
    };
    let e2 = crate::sym::canon::sym_canon(sym(g), e2)?;
    let e2 = crate::sym::sym_m::share_common(sym(g), e2)?;
    {
        let (a, b) = (e.clone(), e2.clone());
        trace_goal(g, CLS_SIMP.get(), |_| {
            Ok(m!(a.clone(), "\n===>\n", b.clone()))
        })?;
    }
    Ok(r.with_expr(e2))
}

/// `preprocessImpl`'s `simpCore e` and its definitional passes (spec 027 FR45): the result, the
/// term the passes leave, and the match gadgets that term holds.
fn native_passes(g: &mut GoalM<'_>, e: &Expr) -> Res<(SimpResult, Expr, u8)> {
    let in_question = is_legacy_normalizer(core(g))? && !observed(core(g));
    let (r, flags) = if in_question {
        let cfg = crate::meta::basic::MetaOps::config_ref(meta(g)).clone();
        preprocess_host::with_post_simp(cfg, || simp_core(grind(g), e.clone()))
    } else {
        (simp_core(grind(g), e.clone()), None)
    };
    let r = r?;
    if let Some(flags) = flags {
        let e2 = r.expr().clone();
        return Ok((r, e2, flags));
    }
    let e2 = instantiate_mvars(meta(g), r.expr().clone());
    let (e2, flags) = native_preprocess_marked(grind(g), e2, Pass::PostSimp)?;
    Ok((r, e2, flags))
}

/// Whether a trace option or the profiler is on: each sees the order of what grind's passes and
/// the `simp` call before them do, which one native question for both would change.
fn observed(m: &mut CoreM<'_>) -> bool {
    use lean_types::lean::data::options::OptionsApi as _;
    let opts = crate::core::rt::core_m::CoreOps::options(m);
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::util::profile::PROFILER.get(),
    );
    opts.has_trace() || crate::core::rt::options::get_bool(&opts, &name, default)
}

/// One of grind's native preprocessing questions on `e` (spec 027 FR45), in a `SimpM` over the
/// grind context's `simp` context and methods and an empty state: the term, and for
/// [`Pass::PostSimp`] the match gadgets it holds.
pub(crate) fn native_preprocess(m: &mut GrindM<'_>, e: Expr, pass: Pass) -> Res<(Expr, u8)> {
    use lean_types::lean::meta::tactic::grind::types::ContextApi;
    let ctx = m.inner().ctx().clone();
    let (sctx, methods) = (ctx.simp().clone(), ctx.simp_methods().clone());
    let meta_m: &mut lean_types::monad::MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
    preprocess_host::preprocess(meta_m, sctx, empty_simp_state(), methods, &e, pass)
}

/// [`native_preprocess`] under the profiler's "grind mark subsingleton", which Lean's
/// `markNestedSubsingletons` runs under.
pub(crate) fn native_preprocess_marked(m: &mut GrindM<'_>, e: Expr, pass: Pass) -> Res<(Expr, u8)> {
    let flags = std::rc::Rc::new(std::cell::Cell::new(0));
    let out = flags.clone();
    let e = crate::grind::handles::profileit_grind(m, "grind mark subsingleton", move |m| {
        let (e, f) = native_preprocess(m, e.clone(), pass)?;
        out.set(f);
        Ok(e)
    })?;
    Ok((e, flags.get()))
}

/// `pushNewFact' prop proof generation`: the fact preprocessed (its proof cast along the
/// rewrite) and queued.
#[lean_obj::lean_export("Lean.Meta.Grind.pushNewFact'", boxed)]
pub fn push_new_fact_prime(g: &mut GoalM<'_>, prop: Expr, proof: Expr, generation: Nat) -> Res<()> {
    let r = crate::grind::simp::preprocess_impl(g, prop.clone())?;
    let prop2 = r.expr().clone();
    let proof = match r.proof_q().get() {
        Some(h) => [prop.clone(), prop2.clone(), h.clone(), proof]
            .into_iter()
            .fold(
                Expr::r#const(EQ_MP.get().clone(), List::from_vec(vec![Level::zero()])),
                Expr::app,
            ),
        None => proof,
    };
    {
        let (a, b) = (prop.clone(), prop2.clone());
        trace(g, CLS_DEBUG_PUSH_NEW_FACT.get(), |_| {
            Ok(m!(a.clone(), " ==> ", b.clone()))
        })?;
    }
    push_new_fact_core(g, prop2, proof, generation)
}

/// `pushNewFact proof generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.pushNewFact", boxed)]
pub fn push_new_fact(g: &mut GoalM<'_>, proof: Expr, generation: Nat) -> Res<()> {
    let prop = crate::grind::meta_calls::infer_type(meta(g), proof.clone())?;
    {
        let p = prop.clone();
        trace(g, CLS_DEBUG_PUSH_NEW_FACT.get(), |_| Ok(m!(p.clone())))?;
    }
    push_new_fact_prime(g, prop, proof, generation)
}

/// `preprocessLight e`: the light pipeline (no normalizer), its definitional passes native (spec
/// 027 FR45).
#[lean_obj::lean_export("Lean.Meta.Grind.preprocessLight", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn preprocess_light(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = instantiate_mvars(meta(g), e);
    let (e, _) = native_preprocess_marked(grind(g), e, Pass::Light)?;
    let e = crate::sym::canon::sym_canon(sym(g), e)?;
    crate::sym::sym_m::share_common(sym(g), e)
}

/// `normLegacy e` (`NormSym.lean`): the legacy `simp`-based normalization step, then the
/// metadata erasure `preprocess` performs after it.
pub fn norm_legacy(m: &mut GrindM<'_>, e: Expr) -> Res<SimpResult> {
    let e =
        crate::meta::basic::MetaOps::instantiate_mvars(m.inner_mut().inner_mut().inner_mut(), e);
    let r = simp_core(m, e)?;
    let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
    let ex = crate::grind::util::erase_irrelevant_mdata(core, r.expr().clone())?;
    Ok(r.with_expr(ex))
}

crate::name! {
    OPT_BACKWARD_GRIND_NORMALIZER = "backward.grind.normalizer",
}

/// `{ s with simp := {} }`'s `modifyGet`: the grind state's `Simp.State`, an empty one left in
/// its place (so the state is not shared while `simp` runs).
fn take_simp_state(m: &mut GrindM<'_>) -> lean_types::lean::meta::tactic::simp::types::State {
    use lean_types::lean::meta::tactic::grind::types::GrindStateApi;
    let simp = m.inner().with_state(|s| s.simp().clone());
    m.inner_mut()
        .state()
        .update(|s| s.with_simp(empty_simp_state()));
    simp
}

/// `Simp.State`'s `{}`: empty caches, no used theorems, no steps, no diagnostics.
fn empty_simp_state() -> lean_types::lean::meta::tactic::simp::types::State {
    use lean_types::lean::meta::tactic::simp::types::{State as SimpState, StateApi};
    use slean_rt::containers::hash_map::HashMapExt;
    use slean_rt::containers::smap::SMapExt;
    let cache: lean_types::lean::data::s_map::SMap<Expr, SimpResult> =
        lean_types::lean::data::s_map::SMap::empty();
    let congr_cache: lean_types::lean_std::data::hash_map::basic::HashMap<Expr, lean_obj::Obj> =
        lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    let dsimp_cache: lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Expr> =
        lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    SimpState::mk(
        cache.into_obj(),
        congr_cache.into_obj(),
        dsimp_cache.into_obj(),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_USED_SIMPS_DEFAULT
            .get()
            .clone(),
        Nat::small(0),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_DIAGNOSTICS_DEFAULT
            .get()
            .clone(),
    )
}

/// `legacySimpCore e` (private): `Simp.mainCore` with the grind context's `simp` context and
/// methods over the grind state's `Simp.State`, under the profiler's "grind simp".
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Simp.0.Lean.Meta.Grind.legacySimpCore",
    boxed
)]
pub fn legacy_simp_core(m: &mut GrindM<'_>, e: Expr) -> Res<SimpResult> {
    crate::grind::handles::profileit_grind(m, "grind simp", move |m| {
        use lean_types::lean::meta::tactic::grind::types::{ContextApi, GrindStateApi};
        let simp = take_simp_state(m);
        let ctx = m.inner().ctx().clone();
        let (sctx, methods) = (ctx.simp().clone(), ctx.simp_methods().clone());
        let meta_m: &mut lean_types::monad::MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
        let r = crate::simp::main::exports::main_core(meta_m, e.clone(), sctx, simp, methods)?;
        let (res, simp) = (r.fst().clone(), r.snd().clone());
        m.inner_mut().state().update(|s| s.with_simp(simp));
        Ok(res)
    })
}

/// `legacyDSimpCore e` (private): as [`legacy_simp_core`], with `Simp.dsimpMainCore` under
/// "grind dsimp".
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Simp.0.Lean.Meta.Grind.legacyDSimpCore",
    boxed
)]
pub fn legacy_d_simp_core(m: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    crate::grind::handles::profileit_grind(m, "grind dsimp", move |m| {
        use lean_types::lean::meta::tactic::grind::types::{ContextApi, GrindStateApi};
        let simp = take_simp_state(m);
        let ctx = m.inner().ctx().clone();
        let (sctx, methods) = (ctx.simp().clone(), ctx.simp_methods().clone());
        let meta_m: &mut lean_types::monad::MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
        let r =
            crate::simp::main::exports::dsimp_main_core(meta_m, e.clone(), sctx, simp, methods)?;
        let (res, simp) = (r.fst().clone(), r.snd().clone());
        m.inner_mut().state().update(|s| s.with_simp(simp));
        Ok(res)
    })
}

// The `Sym` normalizers: `symNorm` and the grind state's `symSimpCore`/`symDSimpCore`.

/// `{}` of a `Sym` simplifier cache (an empty `PHashMap`).
fn empty_sym_cache() -> lean_obj::Obj {
    use slean_rt::containers::PersistentHashMapExt;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
        lean_types::lean::meta::sym::expr_ptr::ExprPtr,
        lean_obj::Obj,
    >::empty()
    .into_obj()
}

/// `{}` of `Sym.Simp.State`.
fn empty_sym_simp_state() -> lean_types::lean::meta::sym::simp::simp_m::State {
    use lean_types::lean::meta::sym::simp::simp_m::{State, StateApi};
    State::mk(
        lean_obj::Nat::small(0),
        empty_sym_cache(),
        empty_sym_cache(),
        empty_sym_cache(),
    )
}

/// `{}` of `Sym.DSimp.State`.
fn empty_sym_d_simp_state() -> lean_types::lean::meta::sym::d_simp::d_simp_m::State {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{State, StateApi};
    // v4.37 added `transientCache` (spec 036 FR4).

    State::mk(lean_obj::Nat::small(0), empty_sym_cache())
}

/// `symNorm e methods dmethods s ds` (`SymM`): `Sym.simp` (default configuration) then
/// `Sym.dsimp` on `e` with its kernel projections folded and `Sym`-preprocessed; the result and
/// the two simplifier states.
pub fn sym_norm(
    s: &mut lean_types::monad::SymM<'_>,
    e: Expr,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    dmethods: &lean_types::lean::meta::sym::d_simp::d_simp_m::Methods,
    st: lean_types::lean::meta::sym::simp::simp_m::State,
    ds: lean_types::lean::meta::sym::d_simp::d_simp_m::State,
) -> Res<(
    SimpResult,
    lean_types::lean::meta::sym::simp::simp_m::State,
    lean_types::lean::meta::sym::d_simp::d_simp_m::State,
)> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{
        Config as DConfig, ConfigApi as DConfigApi, ResultView as DResultView,
    };
    use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi, ResultView};
    let e = crate::grind::util::fold_projs(s.inner_mut(), e)?;
    let e = crate::sym::util::preprocess_expr(s, e)?;
    let e0 = e.clone();
    let (r, st) = crate::sym::simp::simp_m::simp_m_run(
        s,
        methods,
        Config::mk(lean_obj::Nat::small(100_000), lean_obj::Nat::small(2)),
        st,
        move |d| crate::sym::simp::simp_m::simp(d, e0),
    )?;
    let (e, proof) = match r.view() {
        ResultView::Rfl { .. } => (e, lean_types::Option::none()),
        ResultView::Step { e_prime, proof, .. } => {
            (e_prime.clone(), lean_types::Option::some(proof.clone()))
        }
        _ => unreachable!(),
    };
    let e1 = e.clone();
    let (r, ds) = crate::sym::d_simp::d_simp_m::d_simp_m_run(
        s,
        dmethods,
        DConfig::mk(lean_obj::Nat::small(100_000), false),
        ds,
        move |d| crate::sym::d_simp::d_simp_m::dsimp(d, e1),
    )?;
    let e = match r.view() {
        DResultView::Rfl { .. } => e,
        DResultView::Step { e_prime, .. } => e_prime.clone(),
        _ => unreachable!(),
    };
    Ok((SimpResult::mk(e, proof, true), st, ds))
}

/// `symNorm`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.symNorm", boxed)]
pub fn entry_sym_norm(
    s: &mut lean_types::monad::SymM<'_>,
    e: Expr,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
    dmethods: lean_types::lean::meta::sym::d_simp::d_simp_m::Methods,
    st: lean_types::lean::meta::sym::simp::simp_m::State,
    ds: lean_types::lean::meta::sym::d_simp::d_simp_m::State,
) -> Res<
    lean_types::Prod<
        SimpResult,
        lean_types::Prod<
            lean_types::lean::meta::sym::simp::simp_m::State,
            lean_types::lean::meta::sym::d_simp::d_simp_m::State,
        >,
    >,
> {
    use lean_types::ProdApi;
    let (r, st, ds) = sym_norm(s, e, &methods, &dmethods, st, ds)?;
    Ok(lean_types::Prod::new(r, lean_types::Prod::new(st, ds)))
}

/// `symSimpCore e` (private): [`sym_norm`] with the grind context's `Sym` methods over the grind
/// state's simplifier states (taken out while it runs), under the profiler's "grind simp".
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Simp.0.Lean.Meta.Grind.symSimpCore",
    boxed
)]
pub fn sym_simp_core(m: &mut GrindM<'_>, e: Expr) -> Res<SimpResult> {
    crate::grind::handles::profileit_grind(m, "grind simp", move |m| {
        let e = e.clone();
        use lean_types::lean::meta::tactic::grind::types::{ContextApi, GrindStateApi};
        let ctx = m.inner().ctx().clone();
        let (st, ds) = m
            .inner_mut()
            .with_state(|s| (s.sym_simp().clone(), s.sym_d_simp().clone()));
        m.inner_mut().state().update(|s| {
            s.with_sym_simp(empty_sym_simp_state())
                .with_sym_d_simp(empty_sym_d_simp_state())
        });
        let (r, st, ds) = sym_norm(
            m.inner_mut().inner_mut(),
            e,
            ctx.sym_simp_methods(),
            ctx.sym_d_simp_methods(),
            st,
            ds,
        )?;
        m.inner_mut()
            .state()
            .update(|s| s.with_sym_simp(st).with_sym_d_simp(ds));
        Ok(r)
    })
}

/// `symDSimpCore e` (private): `Sym.dsimp` with the grind context's methods over the grind
/// state's `DSimp` state, under the profiler's "grind dsimp".
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Simp.0.Lean.Meta.Grind.symDSimpCore",
    boxed
)]
pub fn sym_d_simp_core(m: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    crate::grind::handles::profileit_grind(m, "grind dsimp", move |m| {
        let e = e.clone();
        use lean_types::lean::meta::sym::d_simp::d_simp_m::{
            Config as DConfig, ConfigApi as DConfigApi, ResultView as DResultView,
        };
        use lean_types::lean::meta::tactic::grind::types::{ContextApi, GrindStateApi};
        let e = crate::grind::util::fold_projs(m.inner_mut().inner_mut().inner_mut(), e)?;
        let e = crate::sym::util::preprocess_expr(m.inner_mut().inner_mut(), e)?;
        let ds = m.inner_mut().with_state(|s| s.sym_d_simp().clone());
        m.inner_mut()
            .state()
            .update(|s| s.with_sym_d_simp(empty_sym_d_simp_state()));
        let dmethods = m.inner().ctx().sym_d_simp_methods().clone();
        let e1 = e.clone();
        let (r, ds) = crate::sym::d_simp::d_simp_m::d_simp_m_run(
            m.inner_mut().inner_mut(),
            &dmethods,
            DConfig::mk(lean_obj::Nat::small(100_000), false),
            ds,
            move |d| crate::sym::d_simp::d_simp_m::dsimp(d, e1),
        )?;
        m.inner_mut().state().update(|s| s.with_sym_d_simp(ds));
        Ok(match r.view() {
            DResultView::Rfl { .. } => e,
            DResultView::Step { e_prime, .. } => e_prime.clone(),
            _ => unreachable!(),
        })
    })
}

/// `normSym e` (`NormSym.lean`): `e` through [`sym_norm`] with the normalizer's `Sym` theorem set
/// (derived from the legacy one on demand) and methods, from empty simplifier states.
pub fn norm_sym(m: &mut GrindM<'_>, e: Expr) -> Res<SimpResult> {
    let thms = crate::grind::norm_sym::mk_norm_sym_theorems(m.inner_mut().inner_mut().inner_mut())?;
    let config = crate::grind::grind_m::get_config(m)?;
    let methods = crate::grind::norm_sym::mk_norm_sym_methods(&config, thms.clone());
    let dmethods = crate::grind::norm_sym::mk_norm_sym_d_simp_methods(&config, thms);
    let (r, _, _) = sym_norm(
        m.inner_mut().inner_mut(),
        e,
        &methods,
        &dmethods,
        empty_sym_simp_state(),
        empty_sym_d_simp_state(),
    )?;
    Ok(r)
}
