//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/DeriveEvalExpr.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0) on lean-obj's safe API: the runtime helper of derived `EvalExpr` instances.

#![forbid(unsafe_code)]

use super::basic::{throw_unsupported_expr, with_whnf};
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `EvalExpr.withSimpleEvalExpr c evalExprImpl e`: `evalExprImpl s args` for `e` (or its WHNF) an
/// application of the constructor `c.s`.
pub fn with_simple_eval_expr(
    m: &mut MetaM<'_>,
    c: &Name,
    eval_expr_impl: &dyn Fn(&mut MetaM<'_>, LString, Vec<Expr>) -> R<Obj>,
    e: &Expr,
) -> R<Obj> {
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    let err_msg = [
        s("\nExpecting `"),
        lean_calls::lean::message::of_const_name(c.clone(), false),
        s("`."),
    ]
    .into_iter()
    .reduce(lean_types::lean::message::MessageData::compose)
    .unwrap();
    with_whnf(m, e, err_msg, |m, e| {
        let f = lean_calls::lean::expr::get_app_fn(&e);
        let Some(ctor) = lean_calls::lean::expr::const_name_q(&f).get().cloned() else {
            return throw_unsupported_expr();
        };
        let NameView::Str { pre, str } = ctor.view() else {
            return throw_unsupported_expr();
        };
        if c != pre {
            return throw_unsupported_expr();
        }
        let args: Vec<Expr> = lean_calls::lean::expr::get_app_args(e.clone())
            .iter()
            .cloned()
            .collect();
        eval_expr_impl(m, str.clone(), args)
    })
}

/// Port entry of `withSimpleEvalExpr`.
pub mod entries {
    use super::*;

    /// `EvalExpr.withSimpleEvalExpr` (its type argument erased).
    pub fn with_simple_eval_expr(
        m: &mut MetaM<'_>,
        c: Name,
        eval_expr_impl: Obj,
        e: Expr,
    ) -> R<Obj> {
        let f = |m: &mut MetaM<'_>, s: LString, xs: Vec<Expr>| -> R<Obj> {
            lean_obj::closure::Closure::from_obj(eval_expr_impl.clone())
                .call(
                    m,
                    vec![s.into_obj(), lean_obj::LArray::from_vec(xs).into_obj()],
                )
                .map_err(Exception::from_obj)
        };
        super::with_simple_eval_expr(m, &c, &f, &e)
    }
}
