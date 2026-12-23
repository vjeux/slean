//! Port of Lean v4.36.0's `src/Lean/Linter/Omit.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the `omit` linter's `run` (`omit._lam_1`) and its node predicate
//! (`omit._lam_0`).

#![forbid(unsafe_code)]

use crate::elab::linter::rt_helpers::{get_linter_options, log_lint};
use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Syntax, SyntaxView};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;

use crate::core::rt::names::name;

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
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
        == name(&["Lean", "Parser", "Command", "omit"])
}

/// `omit.run stx`: with `linter.omit` on, the first `omit` command in `stx` is linted.
pub fn run(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    let lo = get_linter_options(m)?;
    if !crate::elab::linter::init::get_linter_value(
        crate::lean_globals::lean::linter::omit::LINTER_OMIT.get(),
        &lo,
    ) {
        return Ok(());
    }
    if let Some(s) = syntax_find(stx, &is_omit) {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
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
    #[lean_obj::lean_export("Lean.Linter.omit._lam_0", boxed)]
    pub fn lam_0(x: Obj) -> u8 {
        is_omit(&Syntax::from_obj(x)) as u8
    }
    /// `omit._lam_1` (`run`, given the predicate `_lam_0` as `f`).
    #[lean_obj::lean_export(
        "Lean.Linter.omit._lam_1",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_1(m: &mut CommandM<'_>, _f: Obj, stx: Obj) -> Result<Obj, Exception> {
        run(m, &Syntax::from_obj(stx))?;
        Ok(Obj::boxed(0))
    }
}
