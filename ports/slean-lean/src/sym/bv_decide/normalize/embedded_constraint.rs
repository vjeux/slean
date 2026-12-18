//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/EmbeddedConstraint.lean`
//! (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): the embedded constraint substitution pass of
//! the fixpoint pipeline. Hypotheses `h : x = true` become rewrite rules for the other
//! hypotheses, and redundant top-level ones are dropped.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::meta_types::{SimpConfig, SimpConfigApi};
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, OriginApi, SimpTheorems};
use lean_types::lean::meta::tactic::simp::types::Stats;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::PreProcessM;
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

use super::basic::{Res, get_config, meta, mk_pass, with_mvar_context};

crate::name! {
    EQ = "Eq",
    BOOL_TRUE = "Bool.true",
}

lean_obj::import! {
    /// `embeddedConstraintPass._lam_0`: `getPropHyps`, as the pass hands it to `withContext`.
    pap fn get_prop_hyps_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___boxed" / 7;
    /// `embeddedConstraintPass._lam_2 lam₀`: the pass's `run'`.
    pap fn embedded_constraint_run_pap(lam_0: Obj) -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__2___boxed" / 9;
}

/// `embeddedConstraintPass`: the pass named `embeddedConstraintSubstitution`, its `run'` the
/// ported body over `_lam_0`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.EmbeddedConstraint"
)]
pub fn embedded_constraint_pass() -> Pass {
    mk_pass(
        "embeddedConstraintSubstitution",
        embedded_constraint_run_pap(get_prop_hyps_pap().into_obj()),
    )
}

/// `embeddedConstraintPass.run' goal`: `goal.withContext` of the body, `getPropHyps` passed as
/// the compiled pass passes it.
pub fn embedded_constraint_run(
    m: &mut PreProcessM<'_>,
    lam_0: Obj,
    goal: MVarId,
) -> Res<Option<MVarId>> {
    let g = goal.clone();
    with_mvar_context(m, &g, |m| embedded_constraint_body(m, goal, &lam_0))
}

/// The body of the pass in the goal's context (`embeddedConstraintPass._lam_1 goal lam₀`):
/// each `h : x = true` among the propositions becomes a simp theorem (or, for an `x` seen
/// before, a duplicate to clear), then the remaining propositions are simplified with them.
fn embedded_constraint_body(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
    lam_0: &Obj,
) -> Res<Option<MVarId>> {
    let hyps = crate::meta::tactic_util::get_prop_hyps(meta(m))?;
    let mut relevant_hyps: LArray<SimpTheorems> = LArray::new();
    let mut seen = HashSet::<Expr>::empty();
    let mut duplicates: Vec<FVarId> = Vec::new();
    for hyp in hyps {
        let typ = crate::meta::meta_basic::exports::fvar_id_get_type(meta(m), hyp.clone())?;
        // `let_expr Eq _ lhs rhs := typ | continue`
        let Some(eq) = crate::meta::expr_match::safe::app_args(&typ, EQ.get(), 3) else {
            continue;
        };
        let (lhs, rhs) = (&eq[1], &eq[2]);
        // `let_expr Bool.true := rhs | continue`
        if crate::meta::expr_match::safe::app_args(rhs, BOOL_TRUE.get(), 0).is_none() {
            continue;
        }
        if seen.contains(lhs) {
            duplicates.push(hyp);
        } else {
            seen = seen.insert(lhs.clone());
            let local_decl = crate::meta::meta_basic::fvar_id_get_decl(meta(m), &hyp)?;
            let proof = crate::data::vocab::local_context::to_expr(local_decl);
            relevant_hyps = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
                meta(m),
                relevant_hyps,
                Origin::fvar(hyp),
                proof,
                crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
                    .get()
                    .clone(),
            )?;
        }
    }
    let goal = crate::meta::meta_tactic::clear::try_clear_many(meta(m), &goal, &duplicates)?;
    if relevant_hyps.is_empty() {
        return Ok(Some(goal));
    }
    let cfg = get_config(m);
    // `goal.withContext getPropHyps`, by the compiled pass's `_lam_0`.
    let targets: LArray<FVarId> = with_mvar_context(m, &goal, |m| {
        Closure::cast_ref(lam_0)
            .call(m, vec![])
            .map(LArray::from_obj)
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })?;
    let config = <SimpConfig as lean_types::derive_config::LeanDefault>::lean_default()
        .with_fail_if_unchanged(false)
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
        relevant_hyps,
        congr,
        crate::data::data::options::consts::options_empty(),
    );
    let (result, _) = crate::simp::main::simp_goal(
        meta(m),
        goal,
        simp_ctx,
        LArray::new(),
        lean_types::Option::none(),
        true,
        targets,
        <Stats as lean_types::derive::Inhabited>::default_value(),
    )?;
    Ok(result.map(|(_, new_goal)| new_goal))
}

// ----- C entries (the compiled signatures' argument forms)

/// `embeddedConstraintPass._lam_0`: `getPropHyps`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_get_prop_hyps(m: &mut PreProcessM<'_>) -> Res<LArray<FVarId>> {
    crate::meta::tactic_util::get_prop_hyps(meta(m)).map(LArray::from_vec)
}

/// `embeddedConstraintPass._lam_1 goal lam₀`: the pass's body in the goal's context.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_embedded_constraint_body(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
    lam_0: Obj,
) -> Res<lean_types::Option<MVarId>> {
    embedded_constraint_body(m, goal, &lam_0).map(lean_types::Option::from_option)
}

/// `embeddedConstraintPass._lam_2 lam₀ goal`: the pass's `run'`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass._lam_2",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_embedded_constraint_run(
    m: &mut PreProcessM<'_>,
    lam_0: Obj,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    embedded_constraint_run(m, lam_0, goal).map(lean_types::Option::from_option)
}
