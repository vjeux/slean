//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/WF/FloatRecApp.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0): `floatRecApp`, floating the `RecApp` markers out of applications before
//! well-founded recursion.

use lean_calls::lean::expr::{beta, get_app_args, get_app_fn};
use lean_obj::Value;
use lean_obj::closure::Closure;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
use lean_types::monad::{CoreFamily, CoreM};
use lean_types::{Option as LOption, OptionApi};

/// `floatRecApp e`: `(f x) i` with `f x` a `RecApp` marker becomes the marker around `f x i`.
pub fn float_rec_app(m: &mut CoreM<'_>, e: Expr) -> Result<Expr, Exception> {
    let pre = Closure::from_monadic_fn::<CoreFamily>(1, |_m, _args| {
        Ok(TransformStep::r#continue(LOption::none()).into_obj())
    });
    let post = Closure::from_monadic_fn::<CoreFamily>(1, |_m, args| {
        let e = Expr::cast_ref(&args[0]).clone();
        if let ExprView::App { .. } = e.view() {
            let f = get_app_fn(&e);
            if let ExprView::Mdata { data_0: data, expr } = f.view() {
                if crate::rec_app_syntax::mdata_is_rec_app(data) {
                    let body = beta(expr.clone(), get_app_args(e.clone()));
                    return Ok(TransformStep::done(Expr::mdata(data.clone(), body)).into_obj());
                }
            }
        }
        Ok(TransformStep::r#continue(LOption::none()).into_obj())
    });
    lean_calls::lean::elab::pre_definition::wf::float_rec_app::core_transform_at_float_rec_app(
        m,
        e,
        pre.into_obj(),
        post.into_obj(),
    )
}
