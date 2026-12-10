//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/Misc.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `skip`, expression and nested `do` elements. `unless`,
//! `dbg_trace`, `assert!` and `debug_assert!` build their terms by syntax quotation and stay
//! compiled.

use crate::dm::{self, DoElabM, R, name_of};
use crate::do_::basic::{
    arg, do_elem_cont_continue_with_unit, do_elem_cont_ensure_unit_at,
    do_elem_cont_mk_bind_unless_pure, elab_do_seq, mk_monad_app, throw_unsupported_syntax,
};
use crate::do_::pattern_var::is_kind;
use lean_obj::{LeanLazy, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::{DoElemCont, DoElemContApi};
use lean_types::lean::expr::Expr;
use lean_types::{Option as LOption, OptionApi};

static K_DO_SKIP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "InternalSyntax", "doSkip"]));
static K_DO_EXPR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doExpr"]));
static K_DO_NESTED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doNested"]));

/// `elabDoSkip`: `skip`, `pure PUnit.unit` with the continuation's result type checked.
pub fn elab_do_skip(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doSkip| skip%$tk)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_SKIP) {
        return throw_unsupported_syntax();
    }
    let tk = arg(&s, 0);
    let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
    do_elem_cont_continue_with_unit(m, dec)
}

/// `elabDoExpr`: an action, bound to the continuation's result.
pub fn elab_do_expr(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doExpr| $e:term)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_EXPR) {
        return throw_unsupported_syntax();
    }
    let e = arg(&s, 0);
    let r = crate::builtin_do::forward::try_elab_forward_app_q(
        m,
        TSyntax::from_obj(e.clone().into_obj()),
        dec.clone(),
    )?;
    if let Some(r) = r.get() {
        return Ok(r.clone());
    }
    let m_alpha = mk_monad_app(m, dec.result_type().clone())?;
    let e = lean_calls::lean::elab::term::term_elab_m::elab_term_ensuring_type(
        dm::term(m),
        e,
        LOption::some(m_alpha),
        true,
        true,
        LOption::none(),
    )?;
    do_elem_cont_mk_bind_unless_pure(m, dec, e)
}

/// `elabDoNested`: a nested `do` sequence.
pub fn elab_do_nested(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doNested| do $doSeq)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_NESTED) {
        return throw_unsupported_syntax();
    }
    elab_do_seq(m, TSyntax::from_obj(arg(&s, 1).into_obj()), dec, true)
}
