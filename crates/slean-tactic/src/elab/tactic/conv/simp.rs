//! `Lean.Elab.Tactic.Conv.Simp` (`Lean/Elab/Tactic/Conv/Simp.lean`): `applySimpResult` and
//! `simp_match` in `conv` mode.
//!
//! Not ported yet (the compiled originals run): `simp`, `simp?`, `dsimp` and `dsimp?` in
//! `conv` mode, whose simp context elaboration and suggestions stay compiled.

use crate::elab::tactic::basic::with_main_context;
use crate::elab::tactic::conv::basic::{change_lhs, get_lhs, update_lhs};
use crate::runtime::TacticResult;
use lean_types::init::prelude::Syntax;
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

/// `applySimpResult result`: the left-hand side replaced by `result.expr`.
pub fn apply_simp_result(t: &mut TacticM<'_>, result: &SimpResult) -> TacticResult<()> {
    match result.proof_q().get() {
        None => change_lhs(t, result.expr().clone()),
        Some(p) => update_lhs(t, result.expr().clone(), p.clone()),
    }
}

/// `evalSimpMatch`: `simp_match` on the left-hand side.
pub fn eval_simp_match(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let r = lean_calls::lean::meta::tactic::split::simp_match(t.inner_mut().inner_mut(), lhs)?;
        apply_simp_result(t, &r)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn apply_simp_result(t: &mut TacticM<'_>, result: SimpResult) -> TacticResult<()> {
        crate::init_ports();
        super::apply_simp_result(t, &result)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.simpMatch",
        decl = "Lean.Elab.Tactic.Conv.evalSimpMatch",
        lean_src = "Lean/Elab/Tactic/Conv/Simp.lean:26",
        range = "26:52-27:48",
        selection = "26:56-26:69"
    )]
    pub fn eval_simp_match(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_simp_match(t, stx)
    }
}
