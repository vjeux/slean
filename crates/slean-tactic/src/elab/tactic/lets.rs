//! `Lean.Elab.Tactic.Lets` (`Lean/Elab/Tactic/Lets.lean`): the `let_to_have` tactic.
//!
//! Not ported yet (the compiled originals run): `extract_lets` (it lints unused names) and
//! `lift_lets` (its configuration elaborator is generated).

use crate::calls;
use crate::elab::tactic::basic::lift_meta_tactic1;
use crate::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::elab::tactic::location::{expand_opt_location, with_location};
use crate::meta::tactic::lets::{mvar_let_to_have, mvar_let_to_have_local_decl};
use crate::meta::tactic::util::throw_error;
use crate::names;
use crate::runtime::TacticResult;
use crate::syntax;
use lean_obj::LeanStatic;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_LET_TO_HAVE: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_LET_TO_HAVE.set(
        ["Lean", "Parser", "Tactic", "letToHave"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `evalLetToHave`: `let_to_have` or `let_to_have at loc`.
pub fn eval_let_to_have(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_LET_TO_HAVE.get(), 2) {
        return throw_unsupported_syntax();
    }
    let loc = expand_opt_location(&syntax::arg(stx, 1));
    with_location(
        t,
        &loc,
        |t, h| {
            lift_meta_tactic1(t, |m, g| {
                mvar_let_to_have_local_decl(m, g, h, true).map(Some)
            })
        },
        |t| lift_meta_tactic1(t, |m, g| mvar_let_to_have(m, g, true).map(Some)),
        |t, _| {
            throw_error(
                meta(t),
                calls::string_to_message_data("`let_to_have` tactic failed"),
            )
        },
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn eval_let_to_have(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_let_to_have(t, stx)
    }
}
