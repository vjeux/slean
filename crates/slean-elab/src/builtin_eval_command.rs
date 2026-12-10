//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinEvalCommand.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the `#eval`, `#eval!`, `run_cmd`, `run_elab`
//! and `run_meta` commands, which hand their term to `elabEvalCore`.

#![forbid(unsafe_code)]

use crate::macro_arg_util::command_quot;
use crate::quot::{arg, is_of_kind, name};
use lean_obj::LString;
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `elabEvalCore bang tk term expectedType?` (this module's `elabEvalCoreUnsafe`).
    fn elab_eval_core(m: &mut CommandM<'_>, bang: u8, tk: &Syntax, term: Syntax, expected_type: lean_types::Option<lean_types::lean::expr::Expr>) -> Result<lean_obj::Obj, Exception> =
        "l_Lean_Elab_Command_elabEvalCoreUnsafe"(bang, tk, term, expected_type, m..2);
}

fn unsupported<T>() -> R<T> {
    Err(crate::exception::unsupported_syntax_exception())
}

/// `#eval%$tk $term` / `#eval!%$tk $term`: `elabEvalCore bang tk term none`.
fn elab_eval_cmd(m: &mut CommandM<'_>, stx: &Syntax, kind: &str, bang: bool) -> R<()> {
    if !is_of_kind(stx, &name(&["Lean", "Parser", "Command", kind])) {
        return unsupported();
    }
    elab_eval_core(
        m,
        bang as u8,
        &arg(stx, 0),
        arg(stx, 1),
        lean_types::Option::none(),
    )?;
    Ok(())
}

/// `run_cmd`/`run_elab`/`run_meta %$tk $elems`: `elabEvalCore false tk (discard do $elems)` at
/// the monad's `Unit` actions, if the monad is imported.
fn elab_run(m: &mut CommandM<'_>, stx: &Syntax, kind: &str, monad: &[&str], import: &str) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    if !is_of_kind(stx, &name(&["Lean", kind])) {
        return unsupported();
    }
    let (tk, elems) = (arg(stx, 0), arg(stx, 1));
    let env = m.with_state(|s| s.env().clone());
    if !lean_calls::lean::environment::contains(env, name(monad), true) {
        let msg = format!("to use this command, include `import {import}`");
        crate::macro_arg_util::imports::throw_error(
            m,
            lean_calls::lean::message::string_to_message_data(LString::new(&msg)),
        )?;
        unreachable!("throwError returned");
    }
    let q = command_quot(m);
    let discard = q.ident_pre(
        "discard",
        name(&["discard"]),
        vec![Preresolved::decl(
            name(&["Functor", "discard"]),
            lean_types::List::nil(),
        )],
    );
    let do_elems = q.node(
        name(&["Lean", "Parser", "Term", "do"]),
        vec![q.atom("do"), elems],
    );
    let term = q.node(
        name(&["Lean", "Parser", "Term", "app"]),
        vec![discard, q.null(vec![do_elems])],
    );
    let ty = lean_calls::lean::expr::mk_app(
        lean_calls::lean::expr::mk_const(name(monad), lean_types::List::nil()),
        lean_calls::lean::expr::mk_const(name(&["Unit"]), lean_types::List::nil()),
    );
    elab_eval_core(m, 0, &tk, term, lean_types::Option::some(ty))?;
    Ok(())
}

/// Port entries of `BuiltinEvalCommand`.
pub mod entries {
    use super::*;

    /// `elabEval` (a `CommandElab`).
    pub fn elab_eval(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_eval_cmd(m, &stx, "eval", false)
    }

    /// `elabEvalBang` (a `CommandElab`).
    pub fn elab_eval_bang(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_eval_cmd(m, &stx, "evalBang", true)
    }

    /// `elabRunCmd` (a `CommandElab`).
    pub fn elab_run_cmd(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_run(
            m,
            &stx,
            "runCmd",
            &["Lean", "Elab", "Command", "CommandElabM"],
            "Lean.Elab.Command",
        )
    }

    /// `elabRunElab` (a `CommandElab`).
    pub fn elab_run_elab(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_run(
            m,
            &stx,
            "runElab",
            &["Lean", "Elab", "Term", "TermElabM"],
            "Lean.Elab.Term",
        )
    }

    /// `elabRunMeta` (a `CommandElab`).
    pub fn elab_run_meta(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        elab_run(
            m,
            &stx,
            "runMeta",
            &["Lean", "Meta", "MetaM"],
            "Lean.Meta.Basic",
        )
    }

    #[allow(dead_code)]
    fn _n(n: Name) -> Name {
        n
    }
}

// ----- `mkToString`, `mkRepr`, `mkToExpr`: `mkDeltaInstProj` at a class and its projection

lean_obj::import! {
    /// `mkDeltaInstProj inst projFn e ty? tryReduce` (this module's).
    fn mk_delta_inst_proj(m: &mut lean_types::monad::MetaM<'_>, inst: Name, proj_fn: Name, e: lean_types::lean::expr::Expr, ty: lean_types::Option<lean_types::lean::expr::Expr>, try_reduce: u8) -> Result<lean_types::lean::expr::Expr, Exception> =
        "l___private_Lean_Elab_BuiltinEvalCommand_0__Lean_Elab_Command_mkDeltaInstProj"(inst, proj_fn, e, ty, try_reduce, m..4);
}

/// `mkDeltaInstProj ``cls ``proj e ty?` (reducing allowed).
fn delta_proj(
    m: &mut lean_types::monad::MetaM<'_>,
    cls: &[&str],
    proj: &[&str],
    e: lean_types::lean::expr::Expr,
    ty: lean_types::Option<lean_types::lean::expr::Expr>,
) -> R<lean_types::lean::expr::Expr> {
    mk_delta_inst_proj(m, name(cls), name(proj), e, ty, 1)
}

/// Port entries of the `mkDeltaInstProj` wrappers.
pub mod proj_entries {
    use super::*;

    /// `mkToString e ty?`: `toString e`, unfolding `e`'s type to find a `ToString` instance.
    pub fn mk_to_string(
        m: &mut lean_types::monad::MetaM<'_>,
        e: lean_types::lean::expr::Expr,
        ty: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<lean_types::lean::expr::Expr> {
        delta_proj(m, &["ToString"], &["ToString", "toString"], e, ty)
    }

    /// `mkRepr e ty?`: `repr e`, unfolding `e`'s type to find a `Repr` instance.
    pub fn mk_repr(
        m: &mut lean_types::monad::MetaM<'_>,
        e: lean_types::lean::expr::Expr,
        ty: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<lean_types::lean::expr::Expr> {
        delta_proj(m, &["Repr"], &["repr"], e, ty)
    }

    /// `mkToExpr e ty?`: `toExpr e`, unfolding `e`'s type to find a `ToExpr` instance.
    pub fn mk_to_expr(
        m: &mut lean_types::monad::MetaM<'_>,
        e: lean_types::lean::expr::Expr,
        ty: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<lean_types::lean::expr::Expr> {
        delta_proj(m, &["Lean", "ToExpr"], &["Lean", "ToExpr", "toExpr"], e, ty)
    }
}
