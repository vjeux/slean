//! `Lean.Elab.Tactic.Conv.Lets` (`Lean/Elab/Tactic/Conv/Lets.lean`): `lift_lets` and
//! `let_to_have` in `conv` mode.
//!
//! Not ported yet (the compiled original runs): `extract_lets`, which lints unused names.

use crate::calls;
use crate::elab::tactic::basic::{get_main_goal, with_main_context};
use crate::elab::tactic::conv::basic::{change_lhs, get_lhs};
use crate::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::meta::tactic::util::throw_tactic_ex;
use crate::names;
use crate::runtime::TacticResult;
use crate::syntax;
use lean_obj::LeanStatic;
use lean_types::init::meta_types::{
    ExtractLetsConfig, ExtractLetsConfigApi, LiftLetsConfig, LiftLetsConfigApi,
};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_LIFT_LETS: LeanStatic<Name> = LeanStatic::new();
static KIND_LET_TO_HAVE: LeanStatic<Name> = LeanStatic::new();
static NAME_LIFT_LETS: LeanStatic<Name> = LeanStatic::new();
static NAME_LET_TO_HAVE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_LIFT_LETS.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "liftLets"]));
    KIND_LET_TO_HAVE.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "letToHave"]));
    NAME_LIFT_LETS.set(names::simple("lift_lets"));
    NAME_LET_TO_HAVE.set(names::simple("let_to_have"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `{ : LiftLetsConfig }`: `ExtractLetsConfig`'s defaults with `lift` and
/// `preserveBinderNames` set.
pub fn default_lift_lets_config() -> LiftLetsConfig {
    LiftLetsConfig::mk(ExtractLetsConfig::mk(
        false, true, false, true, true, false, true, true, false, true, true,
    ))
}

fn made_no_progress(t: &mut TacticM<'_>, tactic: &Name) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let msg = calls::string_to_message_data("made no progress");
    throw_tactic_ex(meta(t), tactic, &g, Some(&msg))
}

/// `evalLiftLets`: `lift_lets cfg` on the left-hand side.
pub fn eval_lift_lets(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_LIFT_LETS.get(), 2) {
        return throw_unsupported_syntax();
    }
    let config = crate::elab::tactic::config_elabs::elab_lift_lets_config(
        t,
        syntax::arg(stx, 1),
        default_lift_lets_config(),
        true,
    )?;
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let lhs2 = crate::meta::tactic::lets::lift_lets(meta(t), lhs.clone(), config)?;
        if calls::expr_eqv(&lhs, &lhs2) {
            return made_no_progress(t, NAME_LIFT_LETS.get());
        }
        change_lhs(t, lhs2)
    })
}

/// `evalLetToHave`: `let_to_have` on the left-hand side.
pub fn eval_let_to_have(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_LET_TO_HAVE.get(), 1) {
        return throw_unsupported_syntax();
    }
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let lhs2 = lean_calls::lean::meta::let_to_have::let_to_have(meta(t), lhs.clone())?;
        if calls::expr_eqv(&lhs, &lhs2) {
            return made_no_progress(t, NAME_LET_TO_HAVE.get());
        }
        change_lhs(t, lhs2)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.liftLets",
        decl = "Lean.Elab.Tactic.Conv.evalLiftLets",
        lean_src = "Lean/Elab/Tactic/Conv/Lets.lean:55"
    )]
    pub fn eval_lift_lets(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_lift_lets(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.letToHave",
        decl = "Lean.Elab.Tactic.Conv.evalLetToHave",
        lean_src = "Lean/Elab/Tactic/Conv/Lets.lean:70"
    )]
    pub fn eval_let_to_have(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_let_to_have(t, &stx)
    }
}
