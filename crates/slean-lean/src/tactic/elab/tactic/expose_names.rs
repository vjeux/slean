//! `Lean.Elab.Tactic.ExposeNames` (`Lean/Elab/Tactic/ExposeNames.lean`): the `expose_names` tactic.

use crate::tactic::elab::tactic::basic::lift_meta_tactic1;
use crate::tactic::runtime::TacticResult;
use lean_types::init::prelude::Syntax;
use lean_types::monad::TacticM;

/// `evalExposeNames`: `expose_names`.
pub fn eval_expose_names(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic1(t, |m, g| {
        crate::tactic::meta::tactic::expose_names::expose_names(m, &g).map(Some)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.exposeNames",
        decl = "Lean.Elab.Tactic.evalExposeNames",
        lean_src = "Lean/Elab/Tactic/ExposeNames.lean:16"
    )]
    pub fn eval_expose_names(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_expose_names(t, stx)
    }
}
