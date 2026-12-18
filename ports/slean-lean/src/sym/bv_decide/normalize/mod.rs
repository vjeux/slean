//! Ports of `Lean.Meta.Tactic.BVDecide.Normalize`, Lean v4.33.1's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/`.

pub mod ac;
pub mod and_flatten;
pub mod apply_control_flow;
pub mod basic;
pub mod embedded_constraint;
pub mod enums;
pub mod int_to_bit_vec;
pub mod rewrite;
pub mod short_circuit;
pub mod simproc;
pub mod structures;
pub mod type_analysis;

// ----- `Lean/Meta/Tactic/BVDecide/Normalize.lean` (Copyright (c) 2024 Lean FRO, LLC, Apache
// 2.0): `bv_normalize`, the preprocessing of `bv_decide` (a reduced Bitwuzla preprocessor with
// Lean-specific passes).

use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass;
use lean_types::lean_std::tactic::bv_decide::syntax::{BVDecideConfig, BVDecideConfigApi};
use lean_types::monad::{MetaM, PreProcessM};
use lean_types::prelude::*;

use crate::core::rt::message::{MessageData, of_str, of_text};
use basic::{Res, fixpoint_pipeline, get_config, pass_run};

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

lean_obj::global! {
    /// `Lean.Meta.Tactic.BVDecide.Normalize.rewriteRulesPass`
    pub static REWRITE_RULES_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass`
    pub static BV_AC_NORMALIZE_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.andFlatteningPass`
    pub static AND_FLATTENING_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_andFlatteningPass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.embeddedConstraintPass`
    pub static EMBEDDED_CONSTRAINT_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass`
    pub static SHORT_CIRCUIT_PASS: Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass";
}

/// `passPipeline`: the fixpoint passes the configuration enables.
pub fn pass_pipeline(cfg: &BVDecideConfig) -> lean_types::List<Pass> {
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

/// `m!"{header}{g}"`: a trace line followed by the goal.
fn goal_msg(header: &str, g: &MVarId) -> MessageData {
    MessageData::compose(of_str(header), MessageData::of_goal(g.clone()))
}

/// `bvNormalize.go g`: the goal turned into `False` (`falseOrByContra`), the type analysis,
/// structures, enums and fixed-width integer passes as configured, the fixpoint pipeline, then
/// short-circuiting once; `None` when a step closed the goal.
pub fn go(m: &mut PreProcessM<'_>, g: MVarId) -> Res<Option<MVarId>> {
    use crate::lean_globals::lean::meta::tactic::bv_decide::normalize as passes;
    let Some(g1) = crate::tactic::elab::tactic::false_or_by_contra::false_or_by_contra(
        basic::meta(m),
        &g,
        None,
    )?
    else {
        return Ok(None);
    };
    let mut g = g1;
    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
        goal_msg("Running preprocessing pipeline on:\n", &g)
    })?;
    let cfg = get_config(m);
    if cfg.structures() || cfg.enums() {
        let Some(g1) = pass_run(m, passes::type_analysis::TYPE_ANALYSIS_PASS.get(), g)? else {
            return Ok(None);
        };
        g = g1;
    }
    // Structures before enums, the enums pass re-running the part of the structures pass that
    // profits from it.
    if cfg.structures() {
        let Some(g1) = pass_run(m, passes::structures::STRUCTURES_PASS.get(), g)? else {
            return Ok(None);
        };
        g = g1;
    }
    if cfg.enums() {
        let Some(g1) = pass_run(m, passes::enums::ENUMS_PASS.get(), g)? else {
            return Ok(None);
        };
        g = g1;
    }
    if cfg.fixed_int() {
        let Some(g1) = pass_run(m, passes::int_to_bit_vec::INT_TO_BIT_VEC_PASS.get(), g)? else {
            return Ok(None);
        };
        g = g1;
    }
    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
        goal_msg("Running fixpoint pipeline on:\n", &g)
    })?;
    let pipeline = pass_pipeline(&get_config(m));
    let Some(g1) = fixpoint_pipeline(m, &pipeline, g)? else {
        return Ok(None);
    };
    // Short-circuiting once after the fixpoint: it grows the terms to expose short-circuit
    // reasoning to the solver.
    if cfg.short_circuit() {
        pass_run(m, SHORT_CIRCUIT_PASS.get(), g1)
    } else {
        Ok(Some(g1))
    }
}

/// `bvNormalize g cfg`: `go g` run from fresh caches, under a `Preprocessing goal` trace node;
/// `None` when the preprocessing closed the goal.
pub fn bv_normalize(m: &mut MetaM<'_>, g: MVarId, cfg: &BVDecideConfig) -> Res<Option<MVarId>> {
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV.get(),
        crate::core::rt::trace::option_trace_result,
        |_, _| Ok(of_text("Preprocessing goal")),
        |m| {
            let goal = g.clone();
            basic::run(m, cfg, &g, |p| go(p, goal))
        },
        true,
        "",
    )
}

// ----- C entries (the compiled signatures' argument forms)

/// `passPipeline`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.passPipeline", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn entry_pass_pipeline(m: &mut PreProcessM<'_>) -> Res<lean_types::List<Pass>> {
    Ok(pass_pipeline(m.ctx()))
}

/// `bvNormalize g cfg`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.bvNormalize", boxed)]
pub fn entry_bv_normalize(
    m: &mut MetaM<'_>,
    g: MVarId,
    cfg: &BVDecideConfig,
) -> Res<lean_types::Option<MVarId>> {
    bv_normalize(m, g, cfg).map(lean_types::Option::from_option)
}

/// `bvNormalize._lam_0 _`: `"Preprocessing goal"`, the trace node's message.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvNormalize._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn entry_bv_normalize_lam_0(_m: &mut MetaM<'_>, _res: &lean_obj::Obj) -> Res<MessageData> {
    Ok(of_text("Preprocessing goal"))
}

/// `bvNormalize.go g`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.bvNormalize.go",
    boxed
)]
pub fn entry_go(m: &mut PreProcessM<'_>, g: MVarId) -> Res<lean_types::Option<MVarId>> {
    go(m, g).map(lean_types::Option::from_option)
}

/// `m!"Running pass: {pass.name} on\n{goal}"` (`Pass.run`'s message, specialized in `go`).
fn running_pass_msg(pass: &Pass, goal: MVarId) -> MessageData {
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::PassApi;
    MessageData::compose(
        MessageData::compose(
            MessageData::compose(
                of_str("Running pass: "),
                crate::core::rt::message::of_name(pass.name()),
            ),
            of_str(" on\n"),
        ),
        MessageData::of_goal(goal),
    )
}

/// `bvNormalize.go._lam_0 pass goal _`: `Pass.run`'s trace message, specialized.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.bvNormalize.go._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_go_lam_0(
    _m: &mut PreProcessM<'_>,
    pass: Pass,
    goal: MVarId,
    _res: &lean_obj::Obj,
) -> Res<MessageData> {
    Ok(running_pass_msg(&pass, goal))
}

/// `bvNormalize.go._lam_1 pass goal _`: the same message, a second specialization.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.bvNormalize.go._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_go_lam_1(
    _m: &mut PreProcessM<'_>,
    pass: Pass,
    goal: MVarId,
    _res: &lean_obj::Obj,
) -> Res<MessageData> {
    Ok(running_pass_msg(&pass, goal))
}
