//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/Rewrite.lean` (Copyright (c)
//! 2025 Lean FRO, LLC, Apache 2.0): the rewriting pass of the fixpoint pipeline, the
//! `bv_normalize` simp set with the Bitwuzla-style simprocs over a shared operator cache.

use crate::core::rt::message::{MessageData, of_str};
use crate::sym::bv_decide::normalize::basic::{
    PassCache, dsimp_hyp_cached, map_hyps, simp_hyp_cached, simproc_and_then, target_mvar_id,
    with_mvar_context,
};
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::d_simp::d_simp_m::{
    Config as DConfig, ConfigApi as DConfigApi, Methods as DMethods, MethodsApi as DMethodsApi,
    Result as DResult, ResultApi as DResultApi,
};
use lean_types::lean::meta::sym::simp::simp_m::{
    Config, ConfigApi, Methods, MethodsApi, Result as SResult, ResultApi, ResultView,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Hyp, PreProcessContextApi, PreProcessStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::simproc::{OpCache, OpCacheApi};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{DSimpFamily, DSimpM, PreProcessM, SimpFamily};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

lean_obj::import! {
    /// `Sym.Simp.mkDischargerFromSimproc simproc` as a discharger closure.
    pap fn mk_discharger_from_simproc_pap(simproc: Obj) -> Closure = "l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc___boxed" / 12;
}

/// `Sym.Simp.evalGround` (its default configuration) as a simproc.
fn eval_ground_simproc() -> Obj {
    use lean_types::lean::meta::sym::simp::eval_ground::{EvalStepConfig, EvalStepConfigApi};
    let config = EvalStepConfig::mk(Nat::small(255));
    Closure::from_monadic_fn_with::<SimpFamily>(vec![config.into_obj()], 1, |d, caps, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        crate::sym::simp::eval_ground::entry_eval_ground(d, EvalStepConfig::cast_ref(&caps[0]), e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
    .into_obj()
}

/// The pass's `pre`: `simpControl`, with `done` reset so that the arms are still rewritten when
/// the discriminant cannot be resolved.
fn control_pre() -> Obj {
    Closure::from_monadic_fn::<SimpFamily>(1, |d, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        let r = crate::sym::simp::control_flow::simp_control(d, e).map_err(Value::into_obj)?;
        let r = match r.view() {
            ResultView::Rfl {
                context_dependent, ..
            } => SResult::rfl(false, context_dependent),
            ResultView::Step {
                e_prime,
                proof,
                context_dependent,
                ..
            } => SResult::step(e_prime.clone(), proof.clone(), false, context_dependent),
            ResultView::_Phantom(..) => unreachable!(),
        };
        Ok(r.into_obj())
    })
    .into_obj()
}

/// `Normalize.rewriteSimproc cache` as a simproc over the cache's reference.
fn rewrite_simproc_value(cache: &LeanRef<OpCache>) -> Obj {
    Closure::from_monadic_fn_with::<SimpFamily>(
        vec![cache.as_obj().clone()],
        1,
        |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            let cache = LeanRef::<OpCache>::new(caps[0].clone()).expect("an ST.Ref");
            super::simproc::rewrite_simproc(d, &cache, &e)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    )
    .into_obj()
}

/// `thms.rewrite (d := discharger)` as a simproc.
fn theorems_rewrite_with(
    thms: lean_types::lean::meta::sym::simp::theorems::Theorems,
    discharger: Obj,
) -> Obj {
    Closure::from_monadic_fn_with::<SimpFamily>(
        vec![thms.into_obj(), discharger],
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

type DSimproc = fn(&mut DSimpM<'_>, Expr) -> Res<DResult>;

/// `f >> g` on dsimprocs, folded from the right (`DSimproc.andThen`).
fn dsimp_and_then(d: &mut DSimpM<'_>, fs: &[DSimproc], e: Expr) -> Res<DResult> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::ResultView as DView;
    let Some((f, rest)) = fs.split_first() else {
        return Ok(DResult::rfl(false));
    };
    if rest.is_empty() {
        return f(d, e);
    }
    let r = f(d, e.clone())?;
    match r.view() {
        DView::Rfl { done: true } | DView::Step { done: true, .. } => Ok(r),
        DView::Rfl { done: false } => dsimp_and_then(d, rest, e),
        DView::Step {
            e_prime,
            done: false,
        } => {
            let e2 = e_prime.clone();
            match dsimp_and_then(d, rest, e2.clone())?.view() {
                DView::Rfl { done } => Ok(DResult::step(e2, done)),
                DView::Step { e_prime, done } => Ok(DResult::step(e_prime.clone(), done)),
                DView::_Phantom(..) => unreachable!(),
            }
        }
        DView::_Phantom(..) => unreachable!(),
    }
}

fn dsimp_eval_ground(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    use lean_types::lean::meta::sym::d_simp::eval_ground::{EvalStepConfig, EvalStepConfigApi};
    crate::sym::d_simp::eval_ground::eval_ground(d, &EvalStepConfig::mk(Nat::small(255)), e)
}

fn rewrite_dsimproc(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    super::simproc::rewrite_dsimproc(d, &e)
}

/// The pass's `dsimp` pre-processing:
/// `evalGround >> zeta >> zetaDeltaAll >> beta >> rewriteDsimproc`.
const DSIMP_PRE: [DSimproc; 5] = [
    dsimp_eval_ground,
    crate::sym::d_simp::reduce::zeta,
    crate::sym::d_simp::reduce::zeta_delta_all,
    crate::sym::d_simp::reduce::beta,
    rewrite_dsimproc,
];

/// `Array.qsort as lt` (`Init/Data/Array/QSort/Basic.lean`): Lean's quicksort, its pivot and
/// partition, so that the elements `lt` does not order end up where Lean puts them.
fn qsort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool) {
    fn partition<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool, lo: usize, hi: usize) -> usize {
        let mid = (lo + hi) / 2;
        if lt(&v[mid], &v[lo]) {
            v.swap(lo, mid);
        }
        if lt(&v[hi], &v[lo]) {
            v.swap(lo, hi);
        }
        if lt(&v[mid], &v[hi]) {
            v.swap(mid, hi);
        }
        let mut i = lo;
        for k in lo..hi {
            if lt(&v[k], &v[hi]) {
                v.swap(i, k);
                i += 1;
            }
        }
        v.swap(i, hi);
        i
    }
    fn sort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool, lo: usize, hi: usize) {
        if lo < hi {
            let mid = partition(v, lt, lo, hi);
            if mid >= hi {
                return;
            }
            sort(v, lt, lo, mid);
            sort(v, lt, mid + 1, hi);
        }
    }
    if !v.is_empty() {
        let hi = v.len() - 1;
        sort(v, lt, 0, hi);
    }
}

/// `rewriteRulesPass.run'`: every hypothesis put through the `dsimp` pre-processing and the
/// `bv_normalize` simp set (with ground evaluation and the rewriting simprocs); with tracing on,
/// how often each simproc rule fired.
pub fn rewrite_rules_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    use slean_rt::containers::HashMapExt;
    let bv_thms = crate::sym::simp::theorems::sym_simp_extension_get_theorems(
        crate::core::rt::trace::MetaStack::meta_m_mut(m).inner_mut(),
        crate::lean_globals::lean::meta::tactic::bv_decide::attr::BV_NORMALIZE_EXT.get(),
    )?;
    let cfg = m.ctx().config().clone();
    let simp_config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
    let eval_ground = eval_ground_simproc();
    let discharger = mk_discharger_from_simproc_pap(eval_ground.clone()).into_obj();
    // `{}`: four empty maps (the key types do not change the empty map).
    fn empty<T: Value>() -> T {
        T::from_obj(
            lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::empty().into_obj(),
        )
    }
    let cache = LeanRef::alloc(OpCache::mk(empty(), empty(), empty(), empty()));
    // `post := evalGround >> rewriteSimproc cache >> bvThms.rewrite (d := discharger)`
    let post = simproc_and_then(
        eval_ground,
        simproc_and_then(
            rewrite_simproc_value(&cache),
            theorems_rewrite_with(bv_thms, discharger),
        ),
    );
    let simp_methods = Methods::mk(control_pre(), post);
    let dsimp_config = DConfig::mk(cfg.max_steps().clone(), true);
    let dsimp_pre = Closure::from_monadic_fn::<DSimpFamily>(1, |d, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        dsimp_and_then(d, &DSIMP_PRE, e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let dsimp_post =
        Closure::from_monadic_fn::<DSimpFamily>(1, |_d, _args| Ok(DResult::rfl(false).into_obj()));
    let dsimp_methods = DMethods::mk(dsimp_pre.into_obj(), dsimp_post.into_obj());
    let goal = m.with_state(|s| target_mvar_id(s.target()));
    let changed = with_mvar_context(m, &goal, |m| {
        map_hyps(m, |m, hyp| {
            let hyp = rewrite_rules_pass_dsimp(m, &dsimp_methods, &dsimp_config, hyp)?;
            rewrite_rules_pass_simp(m, &simp_methods, &simp_config, &hyp)
        })
    })?;
    if crate::core::rt::trace::is_tracing_enabled_for(
        crate::core::rt::trace::MetaStack::meta_m_mut(m).inner(),
        META_TACTIC_BV.get(),
    ) {
        let stats = cache.get().statistics().clone();
        let mut statistics: Vec<(Name, Nat)> = stats.fold(Vec::new(), |mut v, k, n| {
            v.push((k.clone(), n.clone()));
            v
        });
        qsort(&mut statistics, &|a: &(Name, Nat), b: &(Name, Nat)| {
            a.1 > b.1
        });
        crate::core::rt::trace::with_trace_node(
            m,
            META_TACTIC_BV.get(),
            crate::core::rt::trace::default_trace_result,
            |_, _| Ok(of_str("rewriteRules simproc statistics:")),
            move |m| {
                for (rule, hits) in &statistics {
                    let (rule, hits) = (rule.clone(), hits.clone());
                    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), move || {
                        MessageData::compose(
                            MessageData::compose(
                                crate::data::vocab::message::message_of_name(rule),
                                crate::data::vocab::message_format::string_to_message_data_port(
                                    lean_obj::LString::new(": "),
                                ),
                            ),
                            crate::core::rt::message::of_text_string(lean_obj::LString::new(
                                &hits.to_string(),
                            )),
                        )
                    })?;
                }
                Ok(())
            },
            true,
            "",
        )?;
    }
    Ok(changed)
}

/// `rewriteRulesPass.dsimp methods config hyp`: `hyp` dsimplified with the pass's `Sym.DSimp`
/// cache (`takeRewriteDSimpCache`, `setRewriteDSimpCache`).
pub fn rewrite_rules_pass_dsimp(
    m: &mut PreProcessM<'_>,
    methods: &DMethods,
    config: &DConfig,
    hyp: &Hyp,
) -> Res<Hyp> {
    dsimp_hyp_cached(m, methods, config, hyp)
}

/// `rewriteRulesPass.simp methods config hyp`: `hyp` simplified with the pass's `Sym.Simp` cache
/// (`takeRewriteSimpCache`, `setRewriteSimpCache`).
pub fn rewrite_rules_pass_simp(
    m: &mut PreProcessM<'_>,
    methods: &Methods,
    config: &Config,
    hyp: &Hyp,
) -> Res<Hyp> {
    simp_hyp_cached(m, PassCache::RewriteSimp, methods, config, hyp)
}

/// `rewriteRulesPass._lam_5`: the pass body.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass._lam_5",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_rewrite_rules_run(
    m: &mut PreProcessM<'_>,
    _ext: &Obj,
    _pre: Obj,
    _msg: Obj,
) -> Res<Obj> {
    Ok(Obj::boxed(rewrite_rules_run(m)? as usize))
}

lean_obj::import! {
    /// `rewriteRulesPass._lam_0`, the statistics trace header the pass's body closes over.
    pap fn rewrite_rules_lam_0() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0___boxed" / 13;
    /// `rewriteRulesPass._lam_1`, the simp methods' `pre` the pass's body closes over.
    pap fn rewrite_rules_lam_1() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__1___boxed" / 11;
    /// `rewriteRulesPass._lam_5 bvNormalizeExt lam₁ lam₀`: the pass's `run'` (ported above as
    /// `entry_rewrite_rules_run`).
    pap fn rewrite_rules_run_pap(ext: Obj, lam_1: Obj, lam_0: Obj) -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__5___boxed" / 15;
}

/// `rewriteRulesPass`: the pass named `rewriteRules`, its `run'` the exported body (a closure over
/// native code, as the compiled constant holds it).
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Rewrite"
)]
pub fn rewrite_rules_pass() -> lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass {
    use lean_types::init::prelude::NameApi;
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{Pass, PassApi};
    let run = rewrite_rules_run_pap(
        crate::lean_globals::lean::meta::tactic::bv_decide::attr::BV_NORMALIZE_EXT
            .get()
            .clone(),
        rewrite_rules_lam_1().into_obj(),
        rewrite_rules_lam_0().into_obj(),
    );
    Pass::mk(
        Name::str(Name::anonymous(), lean_obj::LString::new("rewriteRules")),
        run.into_obj(),
    )
}

/// `rewriteRulesPass._lam_0 _`: the header of the simproc statistics trace,
/// `m!"rewriteRules simproc statistics:"`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn rewrite_rules_stats_header(_m: &mut PreProcessM<'_>, _unit: &Obj) -> Result<Obj, Obj> {
    Ok(crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(
            "rewriteRules simproc statistics:",
        )),
    )
    .into_obj())
}

/// `rewriteRulesPass._lam_1 e`: the simp methods' `pre`, `simpControl e` with `done` cleared so
/// that the arms are still rewritten.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass._lam_1",
    via = "Lean.Meta.Sym.Simp.SimpM",
    boxed
)]
pub fn rewrite_rules_pre(m: &mut lean_types::monad::SimpM<'_>, e: Obj) -> Result<Obj, Obj> {
    use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi, ResultView};
    let res =
        crate::sym::simp::control_flow::simp_control(m, lean_types::lean::expr::Expr::from_obj(e))
            .map_err(|ex| ex.into_obj())?;
    Ok(match res.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => SResult::rfl(false, context_dependent),
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => SResult::step(e_prime.clone(), proof.clone(), false, context_dependent),
    }
    .into_obj())
}
