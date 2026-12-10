//! Port of Lean v4.36.0's `src/Lean/Elab/Do/Switch.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): the `do` and nested-action elaborators, choosing the new
//! or the legacy implementation by `backward.do.legacy`. The `toDoElem` macros build syntax by
//! quotation and stay compiled.

use crate::dm::R;
use lean_types::Option as LOption;
use lean_types::init::prelude::Syntax;
use lean_types::lean::expr::Expr;
use lean_types::monad::TermM;

/// `backward.do.legacy.get (← getOptions)`.
fn legacy(m: &TermM<'_>) -> bool {
    let (name, default) =
        slean_core::rt::imports::bool_option(lean_calls::lean::elab::r#do::switch::LEGACY.get());
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let opts = m.inner().inner().ctx().to_cold().options();
    slean_core::rt::options::get_bool(opts, &name, default)
}

/// `elabDo`: the `do` term elaborator.
pub fn elab_do(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> R<Expr> {
    if legacy(m) {
        lean_calls::lean::elab::r#do::legacy::elab_do(m, stx, expected_type_q)
    } else {
        crate::do_::basic::elab_do(m, stx, expected_type_q)
    }
}

/// `elabTermNestedAction`: the nested action `(← e)` elaborator.
pub fn elab_term_nested_action(m: &mut TermM<'_>, stx: Syntax, ty: &LOption<Expr>) -> R<Expr> {
    if legacy(m) {
        lean_calls::lean::elab::r#do::legacy::elab_nested_action(m, &stx, ty)
    } else {
        crate::do_::basic::elab_nested_action(m, stx, ty)
    }
}
