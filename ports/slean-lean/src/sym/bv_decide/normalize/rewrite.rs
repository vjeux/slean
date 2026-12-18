//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/Rewrite.lean` (Copyright (c)
//! 2025 Lean FRO, LLC, Apache 2.0): the rewriting pass of the fixpoint pipeline, `simp` with the
//! `bv_normalize` and `seval` simp sets and simprocs on the propositions not yet in normal form.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::meta_types::{SimpConfig, SimpConfigApi};
use lean_types::lean::expr::{FVarId, MVarId};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass;
use lean_types::lean::meta::tactic::simp::types::Stats;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::PreProcessM;
use lean_types::prelude::*;

use super::basic::{
    Res, check_rewritten, get_config, meta, mk_pass, rewrite_finished, with_mvar_context,
};

lean_obj::import! {
    /// `rewriteRulesPass._lam_1`, the pass's `run'`.
    pap fn rewrite_rules_run_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__1___boxed" / 8;
}

/// `rewriteRulesPass`: the pass named `rewriteRules`, its `run'` the ported body.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Rewrite"
)]
pub fn rewrite_rules_pass() -> Pass {
    mk_pass("rewriteRules", rewrite_rules_run_pap())
}

/// `rewriteRulesPass.getHyps goal`: the goal's propositions not yet rewritten.
pub fn get_hyps(m: &mut PreProcessM<'_>, goal: &MVarId) -> Res<LArray<FVarId>> {
    with_mvar_context(m, goal, get_hyps_lam_0)
}

/// `getHyps._lam_0`, under the goal's context: `(← getPropHyps).filterM (!checkRewritten ·)`.
fn get_hyps_lam_0(m: &mut PreProcessM<'_>) -> Res<LArray<FVarId>> {
    let hyps = crate::meta::tactic_util::get_prop_hyps(meta(m))?;
    Ok(LArray::from_vec(
        hyps.into_iter()
            .filter(|hyp| !check_rewritten(m, hyp))
            .collect(),
    ))
}

/// `rewriteRulesPass._lam_0 start`, under the new goal's context: every proposition marked
/// rewritten (`(← getPropHyps).forM PreProcessM.rewriteFinished`).
fn rewrite_rules_lam_0(m: &mut PreProcessM<'_>, start: &Nat) -> Res<()> {
    let hyps = crate::meta::tactic_util::get_prop_hyps(meta(m))?;
    if *start < Nat::small(hyps.len()) {
        for hyp in hyps {
            rewrite_finished(m, hyp);
        }
    }
    Ok(())
}

/// `rewriteRulesPass.run' goal`: the not yet rewritten propositions simplified with the
/// `bv_normalize` and `seval` simp sets and simprocs; `none` when that closed the goal.
pub fn rewrite_rules_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    use crate::lean_globals::lean::meta::tactic::bv_decide::attr as bv_attr;
    use lean_types::derive_config::LeanDefault;
    let core = meta(m).inner_mut();
    let bv_thms = crate::simp::simp_theorems::exports::simp_extension_get_theorems(
        core,
        bv_attr::BV_NORMALIZE_EXT.get(),
    )?;
    let bv_simprocs = crate::simp::simproc::exports::simproc_extension_get_simprocs(
        core,
        Value::cast_ref(bv_attr::BV_NORMALIZE_SIMPROC_EXT.get()),
    )?;
    let seval_thms = crate::simp::attr::get_s_eval_theorems(core)?;
    let seval_simprocs = crate::simp::simproc::exports::get_seval_simprocs(core)?;
    let cfg = get_config(m);
    let config = <SimpConfig as LeanDefault>::lean_default()
        .with_fail_if_unchanged(false)
        .with_zeta_delta(true)
        // leanprover/lean4/pull/7509
        .with_implicit_def_eq_proofs(false)
        .with_max_steps(cfg.max_steps().clone())
        .with_instances(true);
    let congr = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(
        meta(m).inner_mut(),
    )?;
    let simp_ctx = crate::simp::types::mk_context(
        meta(m),
        config,
        LArray::from_vec(vec![bv_thms, seval_thms]),
        congr,
        crate::data::data::options::consts::options_empty(),
    );
    let hyps = get_hyps(m, &goal)?;
    if hyps.is_empty() {
        return Ok(Some(goal));
    }
    let (result, _) = crate::simp::main::simp_goal(
        meta(m),
        goal,
        simp_ctx,
        LArray::from_vec(vec![bv_simprocs, seval_simprocs]),
        lean_types::Option::none(),
        true,
        hyps,
        <Stats as lean_types::derive::Inhabited>::default_value(),
    )?;
    let Some((_, new_goal)) = result else {
        return Ok(None);
    };
    with_mvar_context(m, &new_goal, |m| rewrite_rules_lam_0(m, &Nat::small(0)))?;
    Ok(Some(new_goal))
}

// ----- C entries (the compiled signatures' argument forms)

/// `rewriteRulesPass._lam_0 start`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_rewrite_rules_lam_0(m: &mut PreProcessM<'_>, start: &Nat) -> Res<()> {
    rewrite_rules_lam_0(m, start)
}

/// `rewriteRulesPass._lam_1 goal`: the pass's `run'`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_rewrite_rules_run(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    rewrite_rules_run(m, goal).map(lean_types::Option::from_option)
}

/// `rewriteRulesPass.getHyps goal`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Rewrite.0.Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass.getHyps",
    boxed
)]
pub fn entry_get_hyps(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<LArray<FVarId>> {
    get_hyps(m, &goal)
}

/// `rewriteRulesPass.getHyps._lam_0`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Rewrite.0.Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass.getHyps._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_get_hyps_lam_0(m: &mut PreProcessM<'_>) -> Res<LArray<FVarId>> {
    get_hyps_lam_0(m)
}
