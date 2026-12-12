//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/Preprocess.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): the preprocessing of a structurally recursive definition's
//! body before `elimRecursion`.

use lean_calls::lean::expr::{beta, get_app_args, get_app_fn, head_beta, is_head_beta_target};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};

use lean_types::OptionApi;
use lean_types::monad::CoreM;

type CoreResult<T> = Result<T, Exception>;

/// `shouldBetaReduce e recFnNames`: a head-beta redex whose function mentions a recursive
/// function.
pub fn should_beta_reduce(e: &Expr, rec_fn_names: LArray<Name>) -> bool {
    if !is_head_beta_target(e, false) {
        return false;
    }
    let (p, _scope_p) = crate::scoped::scoped_fn(1, move |args| {
        let e = Expr::cast_ref(&args[0]);
        let hit = match e.view() {
            ExprView::Const { decl_name, .. } => rec_fn_names.iter().any(|n| {
                <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(
                    n.as_obj(),
                    decl_name.as_obj(),
                )
            }),
            _ => false,
        };
        Obj::boxed(hit as usize)
    });
    lean_calls::lean::util::find_expr::find_q(p.as_obj(), &get_app_fn(e))
        .get()
        .is_some()
}

/// `preprocess e recFnNames numFixedParams`: auxiliary definitions over the recursive calls
/// unfolded, redexes of the recursive functions beta-reduced, and the `RecApp` markers floated
/// out of applications.
pub fn preprocess(
    m: &mut CoreM<'_>,
    e: Expr,
    rec_fn_names: LArray<Name>,
    num_fixed_params: Nat,
) -> CoreResult<Expr> {
    let e = lean_calls::lean::meta::transform::unfold_if_arg_is_app_of(
        m,
        rec_fn_names.clone(),
        num_fixed_params,
        e,
    )?;
    use slean_meta::transform::Step;
    let mut pre = move |_m: &mut CoreM<'_>, e: &Expr| {
        Ok(if should_beta_reduce(e, rec_fn_names.clone()) {
            Step::Visit(head_beta(e.clone()))
        } else {
            Step::Continue(None)
        })
    };
    let mut post = |_m: &mut CoreM<'_>, e: &Expr| {
        if let ExprView::App { .. } = e.view() {
            let f = get_app_fn(e);
            if let ExprView::Mdata { data_0: data, expr } = f.view() {
                if crate::rec_app_syntax::mdata_is_rec_app(data) {
                    let args = get_app_args(e.clone());
                    let body = beta(expr.clone(), args);
                    return Ok(Step::Done(Expr::mdata(data.clone(), body)));
                }
            }
        }
        Ok(Step::Continue(None))
    };
    slean_meta::transform::core_transform(m, &e, &mut pre, &mut post)
}
