//! `Lean.Elab.Tactic.Symm` (`Lean/Elab/Tactic/Symm.lean`): the `symm` and `symm_saturate`
//! tactics.

use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::lift_meta_tactic1;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::elab::tactic::location::{expand_location, with_location};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::location::{Location, LocationApi};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_SYMM: LeanStatic<Name> = LeanStatic::new();
static KIND_SYMM_SATURATE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_SYMM.set(dotted(&["Lean", "Parser", "Tactic", "symm"]));
    KIND_SYMM_SATURATE.set(dotted(&["Lean", "Parser", "Tactic", "symmSaturate"]));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `evalSymm`: `symm` or `symm at loc`.
pub fn eval_symm(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_SYMM.get(), 2) {
        return throw_unsupported_syntax();
    }
    let opt = syntax::arg(stx, 1);
    let loc = match syntax::get_optional(&opt) {
        Some(l) => expand_location(&l),
        None => Location::targets(LArray::new(), true),
    };
    with_location(
        t,
        &loc,
        |t, h| {
            lift_meta_tactic1(t, |m, g| {
                crate::tactic::meta::tactic::symm::exports::apply_symm_at(m, h, g).map(Some)
            })
        },
        |t| {
            lift_meta_tactic1(t, |m, g| {
                crate::tactic::meta::tactic::symm::exports::mvar_apply_symm(m, g).map(Some)
            })
        },
        |t, _| {
            throw_error(
                meta(t),
                calls::string_to_message_data("`symm` made no progress"),
            )
        },
    )
}

/// `evalSymmSaturate`: `symm_saturate`.
pub fn eval_symm_saturate(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_SYMM_SATURATE.get(), 1) {
        return throw_unsupported_syntax();
    }
    lift_meta_tactic1(t, |m, g| {
        crate::tactic::meta::tactic::symm::exports::symm_saturate(m, g).map(Some)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.symm",
        decl = "Lean.Elab.Tactic.evalSymm",
        lean_src = "Lean/Elab/Tactic/Symm.lean:13",
        range = "13:0-20:31",
        selection = "13:4-13:12"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSymm", boxed)]
    pub fn eval_symm(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_symm(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.symmSaturate",
        decl = "Lean.Elab.Tactic.evalSymmSaturate",
        lean_src = "Lean/Elab/Tactic/Symm.lean:23",
        range = "23:0-27:31",
        selection = "23:4-23:20"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSymmSaturate", boxed)]
    pub fn eval_symm_saturate(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_symm_saturate(t, &stx)
    }
}
