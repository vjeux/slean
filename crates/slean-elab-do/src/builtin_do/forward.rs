//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/Forward.lean` (Copyright (c) 2026 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): `do←` bodies forwarding their effects. An
//! application with a `do←` argument reaches `tryElabForwardApp?`'s syntax quotations, so it is
//! handed to the compiled original before any effect.

use crate::dm::{self, DoElabM, R, text};
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::DoElemCont;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::TermM;
use lean_types::{Option as LOption, OptionApi};

/// `elabDoForward`: `do←` outside of a wrapper's last argument is an error.
pub fn elab_do_forward(m: &mut TermM<'_>, _stx: &Syntax, _ty: &LOption<Expr>) -> R<Expr> {
    crate::do_::basic::term_throw_error(
        m,
        text(
            "`do←` may only appear as the last argument of a function application inside an enclosing `do` block, optionally inside a `fun` binder",
        ),
    )
}

/// `forwardHint headApp reason`.
pub fn forward_hint(head_app: TSyntax, reason: MessageData) -> MessageData {
    dm::msg(vec![
        text("`"),
        dm::of_syntax(&Syntax::from_obj(lean_obj::Value::into_obj(head_app))),
        text("` is not a valid `do←` wrapper: "),
        reason,
        text(
            ". The wrapper must have type `(… → m α) → m α` for some `α` that is universally quantified in the wrapper's signature and does not appear elsewhere.",
        ),
    ])
}

/// `tryElabForwardApp? e dec`: `none` unless `e` applies a wrapper to a `do←` body.
pub fn try_elab_forward_app_q(
    m: &mut DoElabM<'_>,
    e: TSyntax,
    dec: DoElemCont,
) -> R<LOption<Expr>> {
    if crate::do_::forward_syntax::forward_match_app_q(e.clone())
        .get()
        .is_none()
    {
        return Ok(LOption::none());
    }
    crate::orig::try_elab_forward_app_q(m, e, dec)
}
