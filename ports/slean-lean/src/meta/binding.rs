//! Port of Lean v4.36.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! `liftMkBindingM` and the binder builders over it (`mkForallFVars`, `mkLambdaFVars`,
//! `mkLetFVars`, `Expr.abstractRangeM`/`abstractM`, `collectForwardDeps`, `elimMVarDeps`). The
//! `MkBindingM` actions themselves (Lean/MetavarContext.lean) stay compiled: each runs with the
//! current local context and quotation context, and the metavariable context, name generator and
//! next macro scope flow back into the Meta and Core states.

#![forbid(unsafe_code)]

use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Result as EResult, ResultView};
use lean_types::lean::expr::{BinderInfo, Expr};
use lean_types::lean::metavar_context::{
    Exception as BindingException, MkBindingMContext, MkBindingMContextApi as _, MkBindingState,
    MkBindingStateApi as _,
};

fn binding_ctx(m: &mut MetaM<'_>) -> MkBindingMContext {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let quot = m.inner().ctx().to_cold().quot_context().clone();
    MkBindingMContext::mk(quot, m.lctx().clone())
}

fn binding_state(m: &mut MetaM<'_>) -> MkBindingState {
    use lean_types::lean::core_m::StateApi as _;
    let mctx = m.mctx().clone();
    let (scope, ngen) = m
        .inner_mut()
        .with_state(|s| (s.next_macro_scope().clone(), s.ngen().clone()));
    // `cache := {}`: an empty `Std.HashMap` (`emptyWithCapacity 8`).
    MkBindingState::mk(
        mctx,
        scope,
        ngen,
        Value::from_obj(slean_rt::containers::hash_map::raw::empty(8)),
    )
}

/// The `match` of `liftMkBindingM` on the action's result.
fn finish<T: Value + Clone>(
    m: &mut MetaM<'_>,
    r: EResult<BindingException, MkBindingState, T>,
) -> MetaResult<T> {
    use lean_types::lean::core_m::StateApi as _;
    let (value, s) = match r.view() {
        ResultView::Ok { a0, a1 } => (Some(a0.clone()), a1.clone()),
        ResultView::Error { a1, .. } => (None, a1.clone()),
        _ => unreachable!(),
    };
    m.set_mctx(s.mctx().clone());
    let (ngen, scope) = (s.ngen().clone(), s.next_macro_scope().clone());
    m.inner_mut()
        .state()
        .update(|st| st.with_ngen(ngen).with_next_macro_scope(scope));
    match value {
        Some(v) => Ok(v),
        None => crate::meta::imports::throw_error_meta(
            m,
            crate::m!(
                "failed to create binder due to failure when reverting variable dependencies"
            ),
        ),
    }
}

/// `liftMkBindingM x` for an `x` given as a Lean closure.
pub fn lift_mk_binding_m(m: &mut MetaM<'_>, x: Obj) -> MetaResult<Obj> {
    let (ctx, st) = (binding_ctx(m), binding_state(m));
    let r: EResult<BindingException, MkBindingState, Obj> = Value::from_obj(
        lean_obj::closure::Closure::from_obj(x).apply(vec![ctx.into_obj(), st.into_obj()]),
    );
    finish(m, r)
}

/// `mkForallFVars xs e usedOnly usedLetOnly generalizeNondepLet binderInfoForMVars`.
pub fn mk_forall_fvars(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
    e: Expr,
    used_only: bool,
    used_let_only: bool,
    generalize_nondep_let: bool,
    bi: BinderInfo,
) -> MetaResult<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    let (ctx, st) = (binding_ctx(m), binding_state(m));
    let r = crate::data::vocab::mk_binding::mctx_mk_forall(
        xs,
        e,
        used_only,
        used_let_only,
        generalize_nondep_let,
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
        &ctx,
        st,
    );
    finish(m, r)
}

/// `mkLambdaFVars xs e usedOnly usedLetOnly etaReduce generalizeNondepLet binderInfoForMVars`.
#[allow(clippy::too_many_arguments)]
pub fn mk_lambda_fvars(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
    e: Expr,
    used_only: bool,
    used_let_only: bool,
    eta_reduce: bool,
    generalize_nondep_let: bool,
    bi: BinderInfo,
) -> MetaResult<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    let (ctx, st) = (binding_ctx(m), binding_state(m));
    let r = crate::data::vocab::mk_binding::mctx_mk_lambda(
        xs,
        e,
        used_only,
        used_let_only,
        eta_reduce,
        generalize_nondep_let,
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
        &ctx,
        st,
    );
    finish(m, r)
}

/// `e.abstractRangeM n xs`.
pub fn abstract_range_m(
    m: &mut MetaM<'_>,
    e: Expr,
    n: &Nat,
    xs: &LArray<Expr>,
) -> MetaResult<Expr> {
    let (ctx, st) = (binding_ctx(m), binding_state(m));
    let r = crate::data::vocab::mk_binding::mctx_abstract_range(e, n, xs, &ctx, st);
    finish(m, r)
}

/// `collectForwardDeps toRevert preserveOrder generalizeNondepLet`.
pub fn collect_forward_deps(
    m: &mut MetaM<'_>,
    to_revert: LArray<Expr>,
    preserve_order: bool,
    generalize_nondep_let: bool,
) -> MetaResult<LArray<Expr>> {
    let (ctx, st) = (binding_ctx(m), binding_state(m));
    let r = crate::data::vocab::mk_binding::mctx_collect_forward_deps(
        to_revert,
        preserve_order,
        generalize_nondep_let,
        &ctx,
        st,
    );
    finish(m, r)
}

/// `elimMVarDeps xs e preserveOrder`.
pub fn elim_mvar_deps(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
    e: Expr,
    preserve_order: bool,
) -> MetaResult<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    let (ctx, st) = (binding_ctx(m), binding_state(m));
    let r = crate::data::vocab::mk_binding::mctx_elim_mvar_deps(xs, e, preserve_order, &ctx, st);
    finish(m, r)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.liftMkBindingM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn lift_mk_binding_m_obj(m: &mut MetaM<'_>, x: Obj) -> MetaResult<Obj> {
        super::lift_mk_binding_m(m, x)
    }
    #[lean_obj::lean_export("Lean.Meta.mkForallFVars", boxed, repr(x5 = u8))]
    pub fn mk_forall_fvars(
        m: &mut MetaM<'_>,
        xs: &LArray<Expr>,
        e: Expr,
        used_only: bool,
        used_let_only: bool,
        generalize_nondep_let: bool,
        bi: BinderInfo,
    ) -> MetaResult<Expr> {
        super::mk_forall_fvars(
            m,
            xs,
            e,
            used_only,
            used_let_only,
            generalize_nondep_let,
            bi,
        )
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.mkLambdaFVars", boxed, repr(x6 = u8))]
    pub fn mk_lambda_fvars(
        m: &mut MetaM<'_>,
        xs: &LArray<Expr>,
        e: Expr,
        used_only: bool,
        used_let_only: bool,
        eta_reduce: bool,
        generalize_nondep_let: bool,
        bi: BinderInfo,
    ) -> MetaResult<Expr> {
        super::mk_lambda_fvars(
            m,
            xs,
            e,
            used_only,
            used_let_only,
            eta_reduce,
            generalize_nondep_let,
            bi,
        )
    }
    /// `mkLetFVars xs e usedLetOnly generalizeNondepLet binderInfoForMVars`.
    #[lean_obj::lean_export("Lean.Meta.mkLetFVars", boxed, repr(x4 = u8))]
    pub fn mk_let_fvars(
        m: &mut MetaM<'_>,
        xs: &LArray<Expr>,
        e: Expr,
        used_let_only: bool,
        generalize_nondep_let: bool,
        bi: BinderInfo,
    ) -> MetaResult<Expr> {
        super::mk_lambda_fvars(
            m,
            xs,
            e,
            false,
            used_let_only,
            false,
            generalize_nondep_let,
            bi,
        )
    }
    #[lean_obj::lean_export("Lean.Expr.abstractRangeM", boxed)]
    pub fn abstract_range_m(
        m: &mut MetaM<'_>,
        e: Expr,
        n: &Nat,
        xs: &LArray<Expr>,
    ) -> MetaResult<Expr> {
        super::abstract_range_m(m, e, n, xs)
    }
    #[lean_obj::lean_export("Lean.Expr.abstractM", boxed)]
    pub fn abstract_m(m: &mut MetaM<'_>, e: Expr, xs: &LArray<Expr>) -> MetaResult<Expr> {
        super::abstract_range_m(m, e, &Nat::small(xs.len()), xs)
    }
    #[lean_obj::lean_export("Lean.Meta.collectForwardDeps", boxed)]
    pub fn collect_forward_deps(
        m: &mut MetaM<'_>,
        to_revert: LArray<Expr>,
        preserve_order: bool,
        generalize_nondep_let: bool,
    ) -> MetaResult<LArray<Expr>> {
        super::collect_forward_deps(m, to_revert, preserve_order, generalize_nondep_let)
    }
    #[lean_obj::lean_export("Lean.Meta.elimMVarDeps", boxed)]
    pub fn elim_mvar_deps(
        m: &mut MetaM<'_>,
        xs: &LArray<Expr>,
        e: Expr,
        preserve_order: bool,
    ) -> MetaResult<Expr> {
        super::elim_mvar_deps(m, xs, e, preserve_order)
    }
}
