//! Port of Lean v4.37.0's `src/Lean/Elab/PreDefinition/Structural/Preprocess.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): the preprocessing of a structurally recursive definition's
//! body before `elimRecursion`.

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};

use lean_types::OptionApi;
use lean_types::monad::CoreM;

type CoreResult<T> = Result<T, Exception>;

/// `shouldBetaReduce e recFnNames`: a head-beta redex whose function mentions a recursive
/// function.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.Preprocess.0.Lean.Elab.Structural.shouldBetaReduce",
    boxed
)]
pub fn should_beta_reduce(e: &Expr, rec_fn_names: LArray<Name>) -> bool {
    if !crate::data::vocab::expr2::is_head_beta_target(e, false) {
        return false;
    }
    let (p, _scope_p) = crate::elab::scoped::scoped_fn(1, move |args| {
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
    crate::data::util::find_expr::find_q(p.as_obj(), &crate::data::vocab::expr::get_app_fn(e))
        .get()
        .is_some()
}

/// Exported `Lean.Elab.Structural.preprocess` (v4.38 pairs `(recFnName, numFixedParams)`).
#[lean_obj::lean_export("Lean.Elab.Structural.preprocess", boxed)]
pub fn preprocess_export(
    m: &mut CoreM<'_>,
    e: Expr,
    rec_fns: LArray<lean_types::Prod<Name, Nat>>,
) -> CoreResult<Expr> {
    use lean_types::ProdApi as _;
    let names = LArray::from_vec(rec_fns.iter().map(|p| p.fst().clone()).collect());
    let num_fixed = rec_fns
        .get(0)
        .map_or_else(|| Nat::small(0), |p| p.snd().clone());
    preprocess(m, e, names, num_fixed)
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
    let e = crate::meta::transform::exports::unfold_if_arg_is_app_of(
        m,
        rec_fn_names.clone(),
        num_fixed_params,
        e,
    )?;
    use crate::meta::transform::Step;
    let mut pre = move |_m: &mut CoreM<'_>, e: &Expr| {
        Ok(if should_beta_reduce(e, rec_fn_names.clone()) {
            Step::Visit(crate::data::vocab::expr2::head_beta(e.clone()))
        } else {
            Step::Continue(None)
        })
    };
    let mut post = |_m: &mut CoreM<'_>, e: &Expr| {
        if let ExprView::App { .. } = e.view() {
            let f = crate::data::vocab::expr::get_app_fn(e);
            if let ExprView::Mdata { data_0: data, expr } = f.view() {
                if crate::elab::rec_app_syntax::mdata_is_rec_app(data) {
                    let args = crate::data::vocab::expr::get_app_args(e.clone());
                    let body = crate::data::vocab::expr2::beta(expr.clone(), args);
                    return Ok(Step::Done(Expr::mdata(data.clone(), body)));
                }
            }
        }
        Ok(Step::Continue(None))
    };
    crate::meta::transform::core_transform(m, &e, &mut pre, &mut post)
}
