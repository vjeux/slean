//! Ports of `Lean.Meta.Tactic.BVDecide.Normalize`, Lean v4.34.1's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/`.

pub mod ac;
pub mod and_flatten;
pub mod basic;
pub mod collect_hyps;
pub mod embedded_constraint;
pub mod enums;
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
    Pass, PreProcessContextApi, PreProcessStateApi, Target, TargetApi, TargetView,
};
use lean_types::lean::meta::tactic::grind::types::{ActionResult, ActionResultView};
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

/// `setupTarget`: an `MVarId` target turned into `False` (`falseOrByContra`, classically) and
/// preprocessed (`Sym.preprocessMVar`); a grind target's hypotheses introduced and asserted
/// (`Grind.Action.intros 0 >> Grind.Action.assertAll`). `true` when that closed the goal.
pub fn setup_target(m: &mut PreProcessM<'_>) -> Res<bool> {
    let target = m.with_state(|s| s.target().clone());
    match target.view() {
        TargetView::MvarIdTarget { mvar } => {
            let meta = m.inner_mut().inner_mut().inner_mut().inner_mut();
            let Some(g) = crate::tactic::elab::tactic::false_or_by_contra::false_or_by_contra(
                meta,
                mvar,
                Some(true),
            )?
            else {
                return Ok(true);
            };
            let g = crate::sym::util::preprocess_mvar(m.inner_mut().inner_mut().inner_mut(), g)?;
            m.state()
                .update(|s| s.with_target(Target::mvar_id_target(g)));
            Ok(false)
        }
        TargetView::GrindTarget { goal } => {
            let a = crate::tactic_meta::grind_elab::builtin_tactic::intros_assert_all(
                lean_obj::Nat::small(0),
            );
            let r: ActionResult = crate::grind::action::action_run(
                m.inner_mut(),
                goal.clone(),
                &lean_obj::Value::into_obj(a),
            )?;
            match r.view() {
                ActionResultView::Closed { .. } => Ok(true),
                ActionResultView::Stuck { gs } => {
                    let gs: Vec<_> = gs.iter().cloned().collect();
                    match gs.as_slice() {
                        [] => Ok(true),
                        [g] => {
                            let t = Target::grind_target(g.clone());
                            m.state().update(|s| s.with_target(t));
                            Ok(false)
                        }
                        _ => crate::meta::imports::throw_error_meta(
                            m.inner_mut().inner_mut().inner_mut().inner_mut(),
                            crate::core::rt::message::of_str(
                                "internalizing grind goal produced multiple goals",
                            ),
                        ),
                    }
                }
                ActionResultView::_Phantom(..) => unreachable!(),
            }
        }
        TargetView::_Phantom(..) => unreachable!(),
    }
}

/// `bvNormalize`: the hypotheses collected from the target run through the preprocessing
/// pipeline; `true` when a pass closed the goal.
pub fn bv_normalize(m: &mut PreProcessM<'_>) -> Res<bool> {
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV.get(),
        crate::core::rt::trace::bool_trace_result,
        |_, _| Ok(crate::core::rt::message::of_str("Preprocessing goal")),
        |m| {
            if setup_target(m)? {
                return Ok(true);
            }
            collect_hyps::collect_target_hyps(m)?;
            run_pipeline(m)
        },
        true,
        "",
    )
}

/// The rest of `bvNormalize`: every pass on the hypotheses collected from the target; `true` when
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

/// `bvNormalize`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.bvNormalize", boxed)]
pub fn entry_bv_normalize(m: &mut PreProcessM<'_>) -> Res<bool> {
    bv_normalize(m)
}

/// `setupTarget`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.setupTarget",
    boxed
)]
pub fn entry_setup_target(m: &mut PreProcessM<'_>) -> Res<bool> {
    setup_target(m)
}
