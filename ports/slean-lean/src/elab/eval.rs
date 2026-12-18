//! Port of Lean v4.37.0's `src/Lean/Elab/Eval.lean` (Copyright (c) 2022 Sebastian Ullrich, Apache
//! 2.0): `evalTerm`, a term elaborated against a type and evaluated.
//!
//! Safe code over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

#![forbid(unsafe_code)]

use lean_obj::{LArray, Obj};
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `withoutModifyingEnv x` in `TermElabM`: `x` on the environment with its asynchronous prefix
/// unlocked, the environment restored afterwards whatever happens.
fn without_modifying_env<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use crate::core::rt::CoreOps;
    let saved = m.inner().inner().env().clone();
    let unlocked = crate::env::environment::unlock_async(saved.clone());
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| unlocked);
    let r = x(m);
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| saved);
    r
}

/// `evalTerm α type value safety`: `value` elaborated against `type` (synthetic metavariables
/// synthesized, none postponed), aborting when metavariables remain, then evaluated; the
/// declarations it adds are discarded.
pub fn eval_term(m: &mut TermM<'_>, ty: &Expr, value: Syntax, safety: u8) -> R<Obj> {
    use crate::meta::basic::MetaOps as _;
    without_modifying_env(m, |m| {
        let v = crate::elab::term::term_elab_m::elab_term_ensuring_type(
            m,
            value,
            lean_types::Option::some(ty.clone()),
            true,
            true,
            lean_types::Option::none(),
        )?;
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
        let v = m.inner_mut().instantiate_mvars(v);
        let mvars = crate::meta::collect_mvars::get_mvars(m.inner_mut(), &v)?;
        if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
            m,
            &LArray::from_vec(mvars),
            lean_types::Option::none(),
        )? {
            return Err(crate::elab::exception::abort_term_exception());
        }
        crate::meta::eval::eval_expr(m.inner_mut(), ty, &v, safety, true)
    })
}

/// `evalTerm α type value safety`.
#[lean_obj::lean_export("Lean.Elab.Term.evalTerm", erased = [0], boxed, repr(x3 = u8))]
pub fn entry_eval_term(
    m: &mut TermM<'_>,
    ty: Expr,
    value: Syntax,
    safety: lean_types::lean::declaration::DefinitionSafety,
) -> R<Obj> {
    eval_term(m, &ty, value, safety as u8)
}

/// `evalTerm`'s `_redArg` form (its erased `α` dropped, the arguments as objects), which
/// downstream compiled code calls.
#[lean_obj::lean_export(
    "Lean.Elab.Term.evalTerm._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn entry_eval_term_red_arg(m: &mut TermM<'_>, ty: Obj, value: Obj, safety: u8) -> R<Obj> {
    eval_term(m, &Expr::from_obj(ty), Syntax::from_obj(value), safety)
}
