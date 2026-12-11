//! Port of Lean v4.36.0's `src/Lean/Linter/Omit.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the `omit` linter's `run` (`omit._lam_1`) and its node predicate
//! (`omit._lam_0`).

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi, Syntax, SyntaxView};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::monad::CommandM;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `omit` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_omit_spec__0"(m..2);
    /// `logLint` at `CommandElabM`, as compiled `omit` specializes it.
    fn log_lint(m: &mut CommandM<'_>, opt: Obj, stx: Syntax, msg: lean_types::lean::message::MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLint___at___00Lean_Linter_omit_spec__1"(opt, stx, msg, m..2);
}

lean_obj::global! {
    /// `linter.omit : Lean.Option Bool`.
    pub static LINTER_OMIT: Obj = "l_Lean_Linter_linter_omit";
}

/// `Syntax.find? stx p`: the first node, in preorder, satisfying `p`.
pub fn syntax_find(stx: &Syntax, p: &dyn Fn(&Syntax) -> bool) -> Option<Syntax> {
    if p(stx) {
        return Some(stx.clone());
    }
    if let SyntaxView::Node { args, .. } = stx.view() {
        for a in args.iter() {
            if let Some(s) = syntax_find(a, p) {
                return Some(s);
            }
        }
    }
    None
}

fn is_omit(stx: &Syntax) -> bool {
    lean_calls::init::prelude::get_kind(stx.clone()) == name(&["Lean", "Parser", "Command", "omit"])
}

/// `omit.run stx`: with `linter.omit` on, the first `omit` command in `stx` is linted.
pub fn run(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    let lo = get_linter_options(m)?;
    if !crate::init::get_linter_value(&name(&["linter", "omit"]), false, &lo) {
        return Ok(());
    }
    if let Some(s) = syntax_find(stx, &is_omit) {
        let msg = lean_calls::lean::message::string_to_message_data(LString::new(
            "`omit` should be avoided in favor of restructuring your `variable` declarations",
        ));
        log_lint(m, LINTER_OMIT.get().clone(), s, msg)?;
    }
    Ok(())
}

/// Port entries of the `omit` linter.
pub mod entries {
    use super::*;

    /// `omit._lam_0`: `(·.isOfKind ``Lean.Parser.Command.omit)`.
    pub fn lam_0(x: Obj) -> u8 {
        is_omit(&Syntax::from_obj(x)) as u8
    }
    /// `omit._lam_1` (`run`, given the predicate `_lam_0` as `f`).
    pub fn lam_1(m: &mut CommandM<'_>, _f: Obj, stx: Obj) -> Result<Obj, Exception> {
        run(m, &Syntax::from_obj(stx))?;
        Ok(Obj::boxed(0))
    }
}
