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

// ---------------------------------------------------------------------------------------------
// `evalMetaEval` (tactic-meta track, module handed over by runtime).

lean_obj::import! {
    /// `recordExtraModUseFromDecl declName isMeta` at `MetaM`, as compiled `evalMetaEval`
    /// specializes it.
    fn record_extra_mod_use_from_decl_meta(m: &mut MetaM<'_>, decl: Name, is_meta: bool) -> Result<Obj, Exception> =
        "l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_evalMetaEval_spec__2"(decl, is_meta, m..4);
}

/// `evalMetaEval α typeName moduleName? e` (`unsafe`): `e`'s value as a `typeName`, compiled and
/// run by `Meta.evalExpr'` (`safety := .partial`) without keeping what that adds to the
/// environment.
pub fn eval_meta_eval(
    m: &mut MetaM<'_>,
    type_name: &Name,
    module_name: Option<&Name>,
    e: &Expr,
) -> Result<Obj, Exception> {
    use slean_core::m;
    use slean_core::rt::core_m::CoreOps as _;
    use slean_meta::basic::MetaOps as _;
    let of_name = |n: &Name| lean_calls::lean::message::of_name(n.clone());
    if !lean_calls::lean::environment::contains(m.inner().env(), type_name.clone(), true) {
        let from = match module_name {
            Some(mn) => m!(" (from `", of_name(mn), "`)"),
            None => m!(""),
        };
        let msg = m!(
            "Error evaluating configuration: the type `",
            of_name(type_name),
            "`",
            from,
            " is not in scope here"
        );
        return crate::port_util::throw_error(m, msg);
    }
    record_extra_mod_use_from_decl_meta(m, type_name.clone(), true)?;
    let e_type = m.infer_type(e.clone())?;
    let c = Expr::r#const(type_name.clone(), lean_types::List::nil());
    if !slean_meta::meta_basic::is_expr_def_eq_guarded(m, c.clone(), e_type.clone())? {
        let has = lean_calls::lean::meta::check::mk_has_type_but_is_expected_msg(
            m,
            e_type,
            c,
            lean_types::Option::none(),
            &lean_obj::LArray::new(),
        )?;
        let msg = m!(
            "Type mismatch. Option value",
            lean_calls::lean::message::inline_expr(e.clone(), lean_obj::Nat::small(30)),
            has
        );
        return crate::port_util::throw_error(m, msg);
    }
    lean_obj::except::try_catch(
        m,
        |m| {
            // `withoutModifyingEnv`: the environment restored whatever the evaluation does.
            let env = m.inner().env();
            // `DefinitionSafety.partial` is 2.
            let r = lean_calls::lean::meta::eval::eval_expr_prime::<Obj>(
                m,
                type_name.clone(),
                e.clone(),
                2,
                true,
            );
            m.inner_mut().modify_env(|_| env);
            r
        },
        |m, ex| {
            let msg = m!(
                "Error evaluating",
                slean_core::rt::message::indent_expr(e),
                "\n\nException: ",
                slean_core::rt::imports::exception_to_message_data(ex)
            );
            crate::port_util::throw_error(m, msg)
        },
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod meta_eval_entries {
    use super::*;

    /// `evalMetaEval α typeName moduleName? e` (its type argument erased).
    pub fn eval_meta_eval(
        m: &mut MetaM<'_>,
        type_name: Name,
        module_name: lean_types::Option<Name>,
        e: Expr,
    ) -> Result<Obj, Exception> {
        super::eval_meta_eval(m, &type_name, module_name.get(), &e)
    }
}
