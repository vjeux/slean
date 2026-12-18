//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/ShortCircuit.lean` (Copyright
//! (c) 2025 Tobias Grosser, Apache 2.0): the short-circuiting pass, which rewrites the
//! hypotheses once with `mul_beq_mul_short_circuit_left` and `_right` (`x1 * y == x2 * y` to
//! `!(!x1 == x2 && !x1 * y == x2 * y)`), so that the solver can avoid bitblasting the products.

use crate::sym::bv_decide::normalize::basic;
use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::meta_types::SimpConfig;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::ConfigWithKey;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, SimpTheorems};
use lean_types::monad::PreProcessM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::static_name! {
    N_MUL_BEQ_MUL_SHORT_CIRCUIT_LEFT = "Std.Tactic.BVDecide.Normalize.BitVec.mul_beq_mul_short_circuit_left";
    N_MUL_BEQ_MUL_SHORT_CIRCUIT_RIGHT = "Std.Tactic.BVDecide.Normalize.BitVec.mul_beq_mul_short_circuit_right";
}

/// `shortCircuitPass.run' goal` (`_lam_1`): its body in the goal's context.
pub fn short_circuit_pass_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    basic::with_mvar_context(m, &goal.clone(), |m| short_circuit_pass_lam_0(m, goal))
}

/// `shortCircuitPass.run'`'s body (`_lam_0`): the hypotheses simplified in one pass with the two
/// short-circuit theorems (`zetaDelta`, the configured step bound, no failure when nothing
/// changes); `none` when that closed the goal.
fn short_circuit_pass_lam_0(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    let mut theorems: LArray<SimpTheorems> = LArray::new();
    for name in [
        N_MUL_BEQ_MUL_SHORT_CIRCUIT_LEFT.get(),
        N_MUL_BEQ_MUL_SHORT_CIRCUIT_RIGHT.get(),
    ] {
        theorems = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
            basic::meta(m),
            theorems,
            Origin::decl(name.clone(), true, false),
            Expr::r#const(name.clone(), List::nil()),
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
                .get()
                .clone(),
        )?;
    }
    let max_steps = basic::get_config(m).max_steps().clone();
    let config = <SimpConfig as lean_types::derive::Inhabited>::default_value()
        .with_fail_if_unchanged(false)
        .with_zeta_delta(true)
        .with_single_pass(true)
        .with_max_steps(max_steps);
    let congr_theorems = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(
        basic::meta(m).inner_mut(),
    )?;
    let simp_ctx = crate::simp::types::mk_context(
        basic::meta(m),
        config,
        theorems,
        congr_theorems,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    );
    let hyps: LArray<_> =
        LArray::from_vec(crate::meta::tactic_util::get_prop_hyps(basic::meta(m))?);
    let stats = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone();
    let (result, _) = crate::simp::main::simp_goal(
        basic::meta(m),
        goal,
        simp_ctx,
        LArray::new(),
        lean_types::Option::none(),
        true,
        hyps,
        stats,
    )?;
    Ok(result.map(|(_, new_goal)| new_goal))
}

// ---- C entries (the compiled signatures' argument forms)

/// `shortCircuitPass._lam_1 goal`: the pass's `run'`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_short_circuit_pass_lam_1(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(short_circuit_pass_run(
        m, goal,
    )?))
}

/// `shortCircuitPass._lam_0 … goal`: the body, given the closed terms its compiled caller passes
/// (the empty theorem array, the left theorem's origin and constant, `simpGlobalConfig`, the
/// right theorem's name components, `true`, `false`, no universe levels and the array capacity
/// `0`), which it builds itself.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_short_circuit_pass_lam_0(
    m: &mut PreProcessM<'_>,
    _theorems: LArray<SimpTheorems>,
    _left_origin: Origin,
    _left: Expr,
    _config: ConfigWithKey,
    _std: LString,
    _tactic: LString,
    _bv_decide: LString,
    _normalize: LString,
    _bit_vec: LString,
    _tt: bool,
    _ff: bool,
    _us: List<Level>,
    _capacity: Nat,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(short_circuit_pass_lam_0(
        m, goal,
    )?))
}

lean_obj::import! {
    /// `shortCircuitPass._lam_1`, the pass's `run'`.
    pap fn short_circuit_pass_run_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass___lam__1___boxed" / 8;
}

/// `shortCircuitPass`: `{ name := `shortCircuitPass, run' }`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.ShortCircuit"
)]
pub fn short_circuit_pass() -> Pass {
    basic::mk_pass("shortCircuitPass", short_circuit_pass_run_pap())
}
