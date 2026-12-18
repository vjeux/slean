//! Ports of `Lean.Meta.Tactic.BVDecide.Normalize`, Lean v4.37.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/`.

pub mod ac;
pub mod and_flatten;
pub mod basic;
pub mod collect_hyps;
pub mod embedded_constraint;
pub mod enums;
pub mod hyp;
pub mod int_to_bit_vec;
pub mod procs;
pub mod reduction;
pub mod rewrite;
pub mod short_circuit;
pub mod simproc;
pub mod structures;
pub mod type_analysis;

// ----- `Lean/Meta/Tactic/BVDecide/Normalize.lean`: `bv_normalize`, the preprocessing of
// `bv_decide` (a reduced Bitwuzla preprocessor with Lean-specific passes).

use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Pass, PreProcessContextApi, PreProcessStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::Hyp;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::PreProcessM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::global! {
    /// `Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass`
    pub static REWRITE_RULES_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass`
    pub static BV_AC_NORMALIZE_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass`
    pub static AND_FLATTENING_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_andFlatteningPass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass`
    pub static EMBEDDED_CONSTRAINT_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.reductionPass`
    pub static REDUCTION_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass`
    pub static SHORT_CIRCUIT_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass";
}

lean_obj::import! {
    /// `Grind.BVDecide.getCaches`: the caches a previous `bv_decide_push` left in the goal.
    fn grind_get_caches(g: &mut lean_types::monad::GoalM<'_>) -> Result<lean_types::lean::meta::tactic::grind::bv_decide::types::Caches, Exception> =
        "l_Lean_Meta_Grind_BVDecide_getCaches"(g..10);
    /// `Grind.BVDecide.setCaches caches`.
    fn grind_set_caches(g: &mut lean_types::monad::GoalM<'_>, caches: lean_types::lean::meta::tactic::grind::bv_decide::types::Caches) -> Result<lean_obj::Obj, Exception> =
        "l_Lean_Meta_Grind_BVDecide_setCaches"(caches, g..10);
}

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

/// `passPipeline`: the fixpoint passes the configuration enables.
pub fn pass_pipeline(m: &mut PreProcessM<'_>) -> lean_types::List<Pass> {
    let cfg = m.ctx().config().clone();
    let mut passes = vec![REWRITE_RULES_PASS.get().clone()];
    if cfg.ac_nf() {
        passes.push(BV_AC_NORMALIZE_PASS.get().clone());
    }
    if cfg.embedded_constraint_subst() && cfg.and_flattening() {
        passes.push(AND_FLATTENING_PASS.get().clone());
    }
    if cfg.embedded_constraint_subst() {
        passes.push(EMBEDDED_CONSTRAINT_PASS.get().clone());
    }
    passes
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, p| lean_types::List::cons(p, l))
}

/// `withCaches x`: `x` with the caches a previous `bv_decide_push` left in the grind goal; in
/// push mode this run's caches are handed back to the goal afterwards.
pub fn with_caches<R>(
    m: &mut PreProcessM<'_>,
    x: impl FnOnce(&mut PreProcessM<'_>) -> Res<R>,
) -> Res<R> {
    if let Some(caches) = basic::with_grind_goal(m, grind_get_caches)? {
        m.state().update(|s| s.with_caches(caches));
    }
    let res = x(m)?;
    // `PreProcessM.isPushMode`
    let push = matches!(
        m.ctx().mode().view(),
        lean_types::lean::meta::tactic::bv_decide::normalize::basic::ModeView::Push
    );
    if push {
        let caches = m.with_state(|s| s.caches().clone());
        basic::with_grind_goal(m, |g| grind_set_caches(g, caches))?;
    }
    Ok(res)
}

/// `bvNormalize hyps?`: the hypotheses (`hyps?`, or those collected from the target) run through
/// the preprocessing pipeline; `true` when a pass closed the goal.
pub fn bv_normalize(m: &mut PreProcessM<'_>, hyps: Option<lean_obj::LArray<Hyp>>) -> Res<bool> {
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV.get(),
        crate::core::rt::trace::bool_trace_result,
        |_, _| Ok(crate::core::rt::message::of_str("Preprocessing goal")),
        move |m| {
            match hyps {
                Some(hyps) => m.state().update(|s| s.with_hypotheses(hyps)),
                None => {
                    if collect_hyps::collect_target_hyps(m)? {
                        return Ok(true);
                    }
                }
            }
            with_caches(m, run_pipeline)
        },
        true,
        "",
    )
}

/// `bvNormalize.runPipeline`: every pass on the hypotheses collected from the target; `true` when
/// a pass closed the goal.
pub fn run_pipeline(m: &mut PreProcessM<'_>) -> Res<bool> {
    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
        crate::core::rt::message::of_str("Running preprocessing pipeline")
    })?;
    let cfg = m.ctx().config().clone();
    if (cfg.structures() || cfg.enums())
        && basic::pass_run(m, crate::lean_globals::lean::meta::tactic::bv_decide::normalize::type_analysis::TYPE_ANALYSIS_PASS.get())?
    {
        return Ok(true);
    }
    if basic::pass_run(m, REDUCTION_PASS.get())? {
        return Ok(true);
    }
    // Structures before enums, the enums pass re-running the part of the structures pass that
    // profits from it.
    if cfg.structures() && basic::pass_run(m, crate::lean_globals::lean::meta::tactic::bv_decide::normalize::structures::STRUCTURES_PASS.get())? {
        return Ok(true);
    }
    if cfg.enums()
        && basic::pass_run(
            m,
            crate::lean_globals::lean::meta::tactic::bv_decide::normalize::enums::ENUMS_PASS.get(),
        )?
    {
        return Ok(true);
    }
    if cfg.fixed_int() && basic::pass_run(m, crate::lean_globals::lean::meta::tactic::bv_decide::normalize::int_to_bit_vec::INT_TO_BIT_VEC_PASS.get())? {
        return Ok(true);
    }
    let pipeline = pass_pipeline(m);
    if basic::fixpoint_pipeline(m, &pipeline)? {
        return Ok(true);
    }
    // Short-circuiting once after the fixpoint: it grows the terms to expose short-circuit
    // reasoning to the solver.
    if cfg.short_circuit() && basic::pass_run(m, SHORT_CIRCUIT_PASS.get())? {
        return Ok(true);
    }
    Ok(false)
}

/// `passPipeline`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.passPipeline", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_pass_pipeline(m: &mut PreProcessM<'_>) -> Res<lean_types::List<Pass>> {
    Ok(pass_pipeline(m))
}

/// `bvNormalize hyps?`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.bvNormalize", boxed)]
pub fn entry_bv_normalize(
    m: &mut PreProcessM<'_>,
    hyps: &lean_types::Option<lean_obj::LArray<Hyp>>,
) -> Res<bool> {
    bv_normalize(m, hyps.get().cloned())
}

/// `bvNormalize.runPipeline`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.bvNormalize.runPipeline",
    boxed
)]
pub fn entry_run_pipeline(m: &mut PreProcessM<'_>) -> Res<bool> {
    run_pipeline(m)
}

/// `withCaches x`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.withCaches", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_with_caches(m: &mut PreProcessM<'_>, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    with_caches(m, |m| {
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(x)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}
