//! `Lean.Elab.Tactic.Rfl` (`Lean/Elab/Tactic/Rfl.lean`): the `apply_rfl` tactic.

use crate::elab::tactic::basic::{lift_meta_finishing_tactic, with_main_context};
use crate::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::names;
use crate::runtime::TacticResult;
use crate::syntax;
use lean_obj::LeanStatic;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

static KIND_APPLY_RFL: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_APPLY_RFL.set(
        ["Lean", "Parser", "Tactic", "applyRfl"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

/// `Rfl.evalApplyRfl`: `apply_rfl`.
pub fn eval_apply_rfl(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_APPLY_RFL.get(), 1) {
        return throw_unsupported_syntax();
    }
    with_main_context(t, |t| {
        lift_meta_finishing_tactic(t, |m, g| {
            lean_calls::lean::meta::tactic::rfl::apply_rfl(m, g).map(drop)
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn eval_apply_rfl(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_apply_rfl(t, &stx)
    }
}
