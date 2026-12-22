//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/WF/FloatRecApp.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0): `floatRecApp`, floating the `RecApp` markers out of applications before
//! well-founded recursion.

use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::monad::CoreM;

/// `floatRecApp e`: `(f x) i` with `f x` a `RecApp` marker becomes the marker around `f x i`
/// (`Core.transform` with that `post`, slean-meta's).
#[lean_obj::lean_export("Lean.Elab.WF.floatRecApp", boxed)]
pub fn float_rec_app(m: &mut CoreM<'_>, e: Expr) -> Result<Expr, Exception> {
    use crate::meta::transform::Step;
    let mut pre = crate::meta::transform::core_continue;
    let mut post = |_m: &mut CoreM<'_>, e: &Expr| {
        if let ExprView::App { .. } = e.view() {
            let f = crate::data::vocab::expr::get_app_fn(e);
            if let ExprView::Mdata { data_0: data, expr } = f.view() {
                if crate::elab::rec_app_syntax::mdata_is_rec_app(data) {
                    let body = crate::data::vocab::expr2::beta(
                        expr.clone(),
                        crate::data::vocab::expr::get_app_args(e.clone()),
                    );
                    return Ok(Step::Done(Expr::mdata(data.clone(), body)));
                }
            }
        }
        Ok(Step::Continue(None))
    };
    crate::meta::transform::core_transform(m, &e, &mut pre, &mut post)
}
