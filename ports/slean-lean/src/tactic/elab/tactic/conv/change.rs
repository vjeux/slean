//! `Lean.Elab.Tactic.Conv.Change` (`Lean/Elab/Tactic/Conv/Change.lean`): `change` in `conv`
//! mode.

use crate::tactic::elab::tactic::basic::with_main_context;
use crate::tactic::elab::tactic::change::{DefeqError, elab_change};
use crate::tactic::elab::tactic::conv::basic::{change_lhs, get_lhs};
use crate::tactic::elab::tactic::elab_term::{
    filter_old_mvars, log_unassigned_and_abort, throw_unsupported_syntax,
};
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

static KIND: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND.set(
        ["Lean", "Parser", "Tactic", "Conv", "change"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

/// `evalChange`: `change e` on the left-hand side.
pub fn eval_change(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND.get(), 2) {
        return throw_unsupported_syntax();
    }
    let e = syntax::arg(stx, 1);
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let saved = crate::tactic::calls::mvar_counter(t.inner_mut().inner_mut());
        let lhs2 = elab_change(t, &lhs, &e, DefeqError::Change)?;
        let mvars: Vec<_> =
            crate::tactic::calls::get_mvars(t.inner_mut().inner_mut(), lhs2.clone())?
                .iter()
                .cloned()
                .collect();
        let old = filter_old_mvars(t.inner_mut().inner_mut(), &mvars, &saved);
        log_unassigned_and_abort(t, &old)?;
        change_lhs(t, lhs2)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.change",
        decl = "Lean.Elab.Tactic.Conv.evalChange",
        lean_src = "Lean/Elab/Tactic/Conv/Change.lean:13",
        range = "13:49-23:31",
        selection = "13:53-13:63"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalChange", boxed)]
    pub fn eval_change(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_change(t, &stx)
    }
}
