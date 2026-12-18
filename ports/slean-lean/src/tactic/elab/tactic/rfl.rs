//! `Lean.Elab.Tactic.Rfl` (`Lean/Elab/Tactic/Rfl.lean`): the `apply_rfl` tactic.

use crate::tactic::elab::tactic::basic::{lift_meta_finishing_tactic, with_main_context};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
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
            crate::tactic::meta::tactic::rfl::exports::apply_rfl(m, g).map(drop)
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// This tactic applies to a goal whose target has the form `x ~ x`, where `~` is a reflexive
    /// relation, that is, a relation which has a reflexive lemma tagged with the attribute [refl].
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.applyRfl",
        decl = "Lean.Elab.Tactic.Rfl.evalApplyRfl",
        lean_src = "Lean/Elab/Tactic/Rfl.lean:19",
        doc,
        doc_end = "\n",
        range = "19:46-22:31",
        selection = "19:50-19:62"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Rfl.evalApplyRfl", boxed)]
    pub fn eval_apply_rfl(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_apply_rfl(t, &stx)
    }
}
