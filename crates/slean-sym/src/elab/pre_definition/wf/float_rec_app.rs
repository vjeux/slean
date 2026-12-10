//! Port of `floatRecApp` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/WF/FloatRecApp.lean` (Copyright (c) 2022 Microsoft Corporation,
//! Apache 2.0): `RecApp` markers on applied functions floated out to the whole application.

use lean_obj::LArray;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_meta::transform::{Step, core_continue, core_transform};

type Res<T> = Result<T, Exception>;

/// `floatRecApp e`: `(mdata recApp f) args` becomes `mdata recApp (f.beta args)`.
pub fn float_rec_app(m: &mut CoreM<'_>, e: &Expr) -> Res<Expr> {
    let mut pre = core_continue;
    let mut post = |_: &mut CoreM<'_>, e: &Expr| -> Res<Step> {
        if matches!(e.view(), ExprView::App { .. }) {
            let mut f = e.clone();
            let mut args = Vec::new();
            while let ExprView::App { r#fn, arg } = f.view() {
                args.push(arg.clone());
                let g = r#fn.clone();
                f = g;
            }
            if let ExprView::Mdata { data_0, expr } = f.view() {
                if lean_calls::lean::elab::rec_app_syntax::is_rec_app(data_0) {
                    args.reverse();
                    let b = lean_calls::lean::expr::beta(expr.clone(), LArray::from_vec(args));
                    return Ok(Step::Done(Expr::mdata(data_0.clone(), b)));
                }
            }
        }
        Ok(Step::Continue(None))
    };
    core_transform(m, e, &mut pre, &mut post)
}

/// `floatRecApp e`.
pub fn entry_float_rec_app(m: &mut CoreM<'_>, e: Expr) -> Res<Expr> {
    float_rec_app(m, &e)
}
