//! `Lean.Elab.Tactic.Congr` (`Lean/Elab/Tactic/Congr.lean`): the `congr` tactic.

use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::lift_meta_tactic;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

static KIND_CONGR: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_CONGR.set(
        ["Lean", "Parser", "Tactic", "congr"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

/// `evalCongr`: `congr` or `congr n`.
pub fn eval_congr(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| congr $[$n?]?)`
    let (true, Some(n)) = (
        syntax::is_of_kind(stx, KIND_CONGR.get()),
        syntax::match_optional_any(&syntax::arg(stx, 1)),
    ) else {
        return throw_unsupported_syntax();
    };
    let depth = match n {
        Some(n) => calls::syntax_to_nat(&n).cut(),
        None => 1_000_000.into(),
    };
    lift_meta_tactic(t, |m, g| {
        crate::tactic::meta::tactic::congr::congr_n(m, &g, depth, true, true)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.congr",
        decl = "Lean.Elab.Tactic.Lean.Elab.Tactic.evalCongr",
        lean_src = "Lean/Elab/Tactic/Congr.lean:13",
        range = "13:38-19:31",
        selection = "13:42-13:51"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Lean.Elab.Tactic.evalCongr", boxed)]
    pub fn eval_congr(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_congr(t, &stx)
    }
}
