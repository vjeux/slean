//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/SymM.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the `SymM` monad's pre-shared terms, hash-consing (`shareCommon`,
//! `shareCommonInc`) with the unfolded-reducible and folded-projection invariants, the issue
//! tracker, and the address-keyed `isDefEqI` cache.
//!
//! `SymM.run` and the extensions' initial states are Rust ([`sym_m_run`] runs a Rust `SymM`
//! action from `MetaM`). Rust code runs the hash-consing actions directly
//! ([`run_share_common`]); the other monadic combinators of the module are still compiled.
//!
//! Safe code over lean-types handles and lean-containers;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::names::{name as names, name_fresh};
use crate::core::rt::trace::TraceM;
use crate::core::rt::views::ExprExt;
use crate::name;
use crate::sym::alpha_share_common_safe::{
    is_unfold_reducible_candidate, share_common_alpha, share_common_alpha_inc,
};
use lean_obj::{Nat, Value};
use lean_types::ProdApi;
use lean_types::init::prelude::{Name, Result as EResult, ResultView};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::{MessageData, TraceData};
use lean_types::lean::meta::sym::alpha_share_common::{AlphaShareCommonState, Context as ShareCtx};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::sym_m::{Config, SharedExprs};
use lean_types::lean::meta::transform::TransformStep;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CoreM, MetaM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, PersistentHashMapExt};

type Res<T> = Result<T, Exception>;
/// `AlphaShareCommon.Cache`.
pub(crate) type Cache = HashMap<ExprPtr, Expr>;

name! {
    FALSE = "False",
    TRUE = "True",
    BOOL_FALSE = "Bool.false",
    BOOL_TRUE = "Bool.true",
    ORDERING_EQ = "Ordering.eq",
    INT = "Int",
    CLS_SYM_ISSUES = "sym.issues",
    CLS_ISSUE = "issue",
    OPT_SYM_DEBUG = "sym.debug",
}

/// The `MetaM` layer of a `SymM` handle.
fn meta<'b, 'a>(s: &'b mut SymM<'a>) -> &'b mut MetaM<'a> {
    s.inner_mut()
}

/// `getEnv`.
fn get_env(s: &SymM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    s.inner().inner().env()
}

/// `throwError msg` in `SymM`: an error at the current reference, with the message context.
pub(crate) fn throw_error<T>(s: &mut SymM<'_>, msg: MessageData) -> Res<T> {
    let r = s.inner().inner().ref_();
    let msg = meta(s).add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `unfoldReducibleStep e`: one step of `unfoldReducible`, unfolding the head of `e` when it is
/// an unfold-reducible candidate.
#[lean_obj::lean_export("Lean.Meta.Sym.unfoldReducibleStep", boxed)]
pub fn unfold_reducible_step(m: &mut MetaM<'_>, e: Expr) -> Res<TransformStep> {
    let decl_name = match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => return Ok(TransformStep::r#continue(lean_types::Option::none())),
    };
    if !is_unfold_reducible_candidate(m.inner().env(), decl_name) {
        return Ok(TransformStep::r#continue(lean_types::Option::none()));
    }
    match crate::meta::whnf::exports::unfold_definition_q(m, e, false)?.get() {
        Some(v) => Ok(TransformStep::visit(v.clone())),
        None => Ok(TransformStep::r#continue(lean_types::Option::none())),
    }
}

/// `e.find? p` (`Lean/Util/FindExpr.lean`) reduced to whether some subterm satisfies `p`:
/// every subterm is visited once (by address), in any order.
pub(crate) fn exists_subterm(e: &Expr, p: &mut impl FnMut(&Expr) -> bool) -> bool {
    let mut seen = slean_leanobj::fx::FxHashSet::default();
    let mut todo = vec![e.clone()];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.obj().addr()) {
            continue;
        }
        if p(&e) {
            return true;
        }
        match e.view() {
            ExprView::App { r#fn, arg } => {
                todo.push(arg.clone());
                todo.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                todo.push(body.clone());
                todo.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body.clone());
                todo.push(value.clone());
                todo.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
            _ => {}
        }
    }
    false
}

/// `isUnfoldReducibleTarget e`: `e` mentions an unfold-reducible constant.
#[lean_obj::lean_export("Lean.Meta.Sym.isUnfoldReducibleTarget", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn is_unfold_reducible_target(c: &mut CoreM<'_>, e: &Expr) -> Res<bool> {
    let env = c.env();
    Ok(exists_subterm(e, &mut |e| match e.view() {
        ExprView::Const { decl_name, .. } => {
            is_unfold_reducible_candidate(env.clone(), decl_name.clone())
        }
        _ => false,
    }))
}

/// Runs `k` on `share`, a hash-consing state, and returns its value or its error and the new
/// state (an `AlphaShareCommonM` action's result).
fn share_step(
    share: AlphaShareCommonState,
    k: impl FnOnce(AlphaShareCommonState) -> EResult<Cache, AlphaShareCommonState, Expr>,
) -> (Result<Expr, Cache>, AlphaShareCommonState) {
    let r = k(share);
    match r.view() {
        ResultView::Ok { a0, a1 } => (Ok(a0.clone()), a1.clone()),
        ResultView::Error { a0, a1 } => (Err(a0.clone()), a1.clone()),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `{}`: the empty hash-consing state.
fn empty_share_state() -> AlphaShareCommonState {
    use slean_rt::containers::PersistentHashSetExt;
    type Set = lean_types::lean::data::persistent_hash_set::PersistentHashSet<
        lean_types::lean::meta::sym::alpha_share_common::AlphaKey,
    >;
    AlphaShareCommonState::mk(Set::empty().into_obj())
}

/// `mkSharedExprs` (private): the pre-shared terms, on its `AlphaShareCommonM` result.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.mkSharedExprs", boxed)]
pub fn mk_shared_exprs(
    ctx: &ShareCtx,
    s: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, SharedExprs> {
    let mut share = s;
    let mut shared = |e: Expr| -> Result<Expr, Cache> {
        let st = std::mem::replace(&mut share, empty_share_state());
        let (r, st) = share_step(st, |st| share_common_alpha_inc(e, ctx, st));
        share = st;
        r
    };
    let c = |n: &Name| Expr::r#const(n.clone(), lean_types::List::nil());
    let r = (|| {
        let false_expr = shared(c(FALSE.get()))?;
        let true_expr = shared(c(TRUE.get()))?;
        let bfalse_expr = shared(c(BOOL_FALSE.get()))?;
        let btrue_expr = shared(c(BOOL_TRUE.get()))?;
        // `mkNatLit 0`: `OfNat.ofNat Nat 0 (instOfNatNat 0)`, not the raw literal.
        let nat_z_expr = shared(crate::data::vocab::expr::mk_nat_lit(Nat::small(0)))?;
        let ord_eq_expr = shared(c(ORDERING_EQ.get()))?;
        let int_expr = shared(c(INT.get()))?;
        Ok(SharedExprs::mk(
            true_expr,
            false_expr,
            nat_z_expr,
            btrue_expr,
            bfalse_expr,
            ord_eq_expr,
            int_expr,
        ))
    })();
    match r {
        Ok(v) => EResult::ok(v, share),
        Err(cache) => EResult::error(cache, share),
    }
}

/// `getSharedExprs`.
#[lean_obj::lean_export("Lean.Meta.Sym.getSharedExprs", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_shared_exprs(s: &mut SymM<'_>) -> Res<SharedExprs> {
    Ok(s.ctx().shared_exprs().clone())
}

/// `getTrueExpr`.
#[lean_obj::lean_export("Lean.Meta.Sym.getTrueExpr", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_true_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().true_expr().clone())
}

/// `isTrueExpr e`.
#[lean_obj::lean_export("Lean.Meta.Sym.isTrueExpr", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn is_true_expr(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(e.ptr_eq(s.ctx().shared_exprs().true_expr()))
}

/// `getFalseExpr`.
#[lean_obj::lean_export("Lean.Meta.Sym.getFalseExpr", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_false_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().false_expr().clone())
}

/// `isFalseExpr e`.
#[lean_obj::lean_export("Lean.Meta.Sym.isFalseExpr", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn is_false_expr(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(e.ptr_eq(s.ctx().shared_exprs().false_expr()))
}

/// `getBoolTrueExpr`.
#[lean_obj::lean_export("Lean.Meta.Sym.getBoolTrueExpr", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_bool_true_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().btrue_expr().clone())
}

/// `isBoolTrueExpr e`.
#[lean_obj::lean_export("Lean.Meta.Sym.isBoolTrueExpr", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn is_bool_true_expr(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(e.ptr_eq(s.ctx().shared_exprs().btrue_expr()))
}

/// `getBoolFalseExpr`.
#[lean_obj::lean_export("Lean.Meta.Sym.getBoolFalseExpr", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_bool_false_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().bfalse_expr().clone())
}

/// `isBoolFalseExpr e`.
#[lean_obj::lean_export("Lean.Meta.Sym.isBoolFalseExpr", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn is_bool_false_expr(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(e.ptr_eq(s.ctx().shared_exprs().bfalse_expr()))
}

/// `getNatZeroExpr`.
#[lean_obj::lean_export("Lean.Meta.Sym.getNatZeroExpr", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_nat_zero_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().nat_z_expr().clone())
}

/// `getOrderingEqExpr`.
#[lean_obj::lean_export("Lean.Meta.Sym.getOrderingEqExpr", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_ordering_eq_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().ord_eq_expr().clone())
}

/// `getIntExpr`.
#[lean_obj::lean_export("Lean.Meta.Sym.getIntExpr", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_int_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().int_expr().clone())
}

/// `runShareCommonM k ctx` for a Rust hash-consing action: `k` runs on the `SymM` hash-consing
/// state, taken out of the state while it runs (so it can be updated in place), and the state
/// it leaves is stored back whether it succeeds or not.
pub fn run_share_common(
    s: &mut SymM<'_>,
    k: impl FnOnce(AlphaShareCommonState) -> EResult<Cache, AlphaShareCommonState, Expr>,
) -> Result<Expr, Cache> {
    let mut st = s.state();
    let mut share = None;
    st.update(|st| {
        share = Some(st.share().clone());
        st.with_share(empty_share_state())
    });
    let (r, share) = share_step(share.expect("the state was read"), k);
    st.update(|st| st.with_share(share));
    r
}

/// `withoutShareCommonChecks`' and the checks' `AlphaShareCommon.Context` without checks.
fn unchecked_share_ctx(s: &SymM<'_>) -> ShareCtx {
    ShareCtx::mk(get_env(s), false, false)
}

/// `checkedShareCtx` (private): the `AlphaShareCommon` context with the checks enabled by the
/// current configuration.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.checkedShareCtx", boxed, red_arg(x0 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn checked_share_ctx(s: &mut SymM<'_>) -> Res<ShareCtx> {
    let config = s.ctx().config();
    Ok(ShareCtx::mk(
        get_env(s),
        config.enforce_unfold_reducible(),
        config.enforce_fold_projs(),
    ))
}

/// `repairShareViolation e` (private): restores the `SymM` invariants of the configuration.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.repairShareViolation", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn repair_share_violation(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    let config = s.ctx().config().clone();
    let mut e = e;
    if config.enforce_unfold_reducible() {
        e = unfold_reducible(meta(s), e)?;
    }
    if config.enforce_fold_projs() {
        e = fold_projs(meta(s), e)?;
    }
    if config.enforce_unfold_reducible() {
        e = unfold_reducible(meta(s), e)?;
    }
    Ok(e)
}

/// `shareCommonWithoutChecks e` (the default empty cache).
pub fn share_common_without_checks_fresh(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    share_common_without_checks(s, e, Cache::empty())
}

/// `shareCommonWithoutChecks e cache`: hash-consing without the invariant checks, reusing the
/// results in `cache`.
#[lean_obj::lean_export("Lean.Meta.Sym.shareCommonWithoutChecks", boxed)]
pub fn share_common_without_checks(s: &mut SymM<'_>, e: Expr, cache: Cache) -> Res<Expr> {
    let ctx = unchecked_share_ctx(s);
    match run_share_common(s, |st| share_common_alpha(e, cache, &ctx, st)) {
        Ok(e) => Ok(e),
        // `unreachable!`: no check fails when they are disabled.
        Err(_) => crate::sym::sym_m::panic_unreachable(),
    }
}

/// `unreachable!` in `SymM`: Lean's panic message, then `default` (an error).
fn panic_unreachable<T>() -> Res<T> {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = slean_init::core_data::init::prelude::panic(
        &none,
        lean_obj::LString::new(
            "PANIC at Lean.Meta.Sym.shareCommonWithoutChecks Lean.Meta.Sym.SymM:401:16: unreachable code has been reached",
        ),
    );
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// `repairAndShare e cache` (private): after a check violation, repairs `e` and hash-conses it
/// again without checks.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.repairAndShare", boxed)]
pub fn repair_and_share(s: &mut SymM<'_>, e: Expr, cache: Cache) -> Res<Expr> {
    if e.loose_bvar_range() > 0 {
        let msg = crate::m!(
            "internal error, expression has loose bound variables at `shareCommon`",
            crate::core::rt::message::indent_expr(&e)
        );
        return throw_error(s, msg);
    }
    let e = repair_share_violation(s, e)?;
    share_common_without_checks(s, e, cache)
}

/// `shareCommon e`: `e` maximally shared, the configuration's invariants restored.
#[lean_obj::lean_export("Lean.Meta.Sym.shareCommon", boxed)]
pub fn share_common(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    let ctx = checked_share_ctx(s)?;
    let e2 = e.clone();
    match run_share_common(s, |st| share_common_alpha(e2, Cache::empty(), &ctx, st)) {
        Ok(r) => Ok(r),
        Err(cache) => repair_and_share(s, e, cache),
    }
}

/// `shareCommonInc e`: incremental hash-consing of `e`, built from shared subterms.
#[lean_obj::lean_export("Lean.Meta.Sym.shareCommonInc", boxed)]
pub fn share_common_inc(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    let ctx = checked_share_ctx(s)?;
    let e2 = e.clone();
    match run_share_common(s, |st| share_common_alpha_inc(e2, &ctx, st)) {
        Ok(r) => Ok(r),
        Err(_) => repair_and_share(s, e, Cache::empty()),
    }
}

/// `isMaxShared e` (Lean v4.37.0's `src/Lean/Meta/Sym/SymM.lean`): `e` is in the table of
/// maximally shared terms. Only the root is looked up: a term enters the table only after its
/// subterms.
pub fn is_max_shared(s: &mut SymM<'_>, e: &Expr) -> bool {
    use crate::sym::alpha_share_common_safe::{Set, find};
    s.with_state(|st| {
        find(Set::cast_ref(st.share().set()), e)
            .is_some_and(|prev| crate::sym::expr_ptr::is_same_expr(&prev, e))
    })
}

/// The export of `isMaxShared e`.
#[lean_obj::lean_export("Lean.Meta.Sym.isMaxShared", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_is_max_shared(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(is_max_shared(s, e))
}

/// `getLetValueS? fvarId` (Lean v4.37.0's `src/Lean/Meta/Sym/SymM.lean`): the value of the
/// let-variable `fvarId`, maximally shared. A local context that `SymM` did not preprocess, e.g.,
/// the one of a `grind` goal, may contain values that are not: they are shared once and cached in
/// the state's `letValue`.
pub fn get_let_value_s_q(s: &mut SymM<'_>, fvar_id: &FVarId) -> Res<Option<Expr>> {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use slean_rt::containers::PersistentHashMapExt as _;
    let Some(v) = crate::meta::meta_basic::exports::fvar_id_get_value_q(
        s.inner_mut(),
        fvar_id.clone(),
        false,
    )?
    .get()
    .cloned() else {
        return Ok(None);
    };
    if is_max_shared(s, &v) {
        return Ok(Some(v));
    }
    let cached = s.with_state(|st| {
        PersistentHashMap::<FVarId, Expr>::cast_ref(st.let_value())
            .find(fvar_id)
            .cloned()
    });
    if let Some(v) = cached {
        return Ok(Some(v));
    }
    let v = share_common(s, v)?;
    let (k, v2) = (fvar_id.clone(), v.clone());
    s.state().update(|st| {
        let m = PersistentHashMap::<FVarId, Expr>::from_obj(st.let_value().clone()).insert(k, v2);
        st.with_let_value(m.into_obj())
    });
    Ok(Some(v))
}

/// The export of `getLetValueS? fvarId`.
#[lean_obj::lean_export("Lean.Meta.Sym.getLetValueS?", boxed)]
pub fn entry_get_let_value_s_q(s: &mut SymM<'_>, fvar_id: FVarId) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::from_option(get_let_value_s_q(
        s, &fvar_id,
    )?))
}

/// `share e` (`shareCommonInc`).
#[lean_obj::lean_export("Lean.Meta.Sym.share", boxed)]
pub fn share(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    share_common_inc(s, e)
}

/// `isDebugEnabled`: `sym.debug` was set when the `SymM` block started.
#[lean_obj::lean_export("Lean.Meta.Sym.isDebugEnabled", boxed)]
pub fn is_debug_enabled(s: &mut SymM<'_>) -> Res<bool> {
    Ok(s.with_state(|st| st.debug()))
}

/// `getConfig`.
#[lean_obj::lean_export("Lean.Meta.Sym.getConfig", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_config(s: &mut SymM<'_>) -> Res<Config> {
    Ok(s.ctx().config().clone())
}

/// `reportIssue msg`: records `msg` (with its message context) as an issue, and traces it.
#[lean_obj::lean_export("Lean.Meta.Sym.reportIssue", boxed)]
pub fn report_issue(s: &mut SymM<'_>, msg: MessageData) -> Res<()> {
    let msg = meta(s).add_message_context(msg)?;
    let data = TraceData::mk(
        CLS_ISSUE.get().clone(),
        lean_types::Option::none(),
        0.0,
        0.0,
        true,
        lean_obj::LString::new(""),
    );
    let issue = MessageData::trace(data, msg.clone(), lean_obj::LArray::new());
    s.state().update(|st| {
        let issues = st.issues().clone();
        st.with_issues(lean_types::List::cons(issue, issues))
    });
    crate::core::rt::trace::trace(meta(s), CLS_SYM_ISSUES.get(), || msg)?;
    Ok(())
}

/// `reportIssueIfVerbose msg`.
#[lean_obj::lean_export("Lean.Meta.Sym.reportIssueIfVerbose", boxed)]
pub fn report_issue_if_verbose(s: &mut SymM<'_>, msg: MessageData) -> Res<()> {
    if s.ctx().config().verbose() {
        report_issue(s, msg)?;
    }
    Ok(())
}

/// `reportDbgIssue msg`: an issue only when `verbose` and the `sym.debug` option are set.
#[lean_obj::lean_export("Lean.Meta.Sym.reportDbgIssue", boxed)]
pub fn report_dbg_issue(s: &mut SymM<'_>, msg: MessageData) -> Res<()> {
    if s.ctx().config().verbose()
        && crate::core::rt::options::get_bool(
            s.inner().inner().options(),
            OPT_SYM_DEBUG.get(),
            false,
        )
    {
        report_issue(s, msg)?;
    }
    Ok(())
}

/// `getIssues`.
#[lean_obj::lean_export("Lean.Meta.Sym.getIssues", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_issues(s: &mut SymM<'_>) -> Res<lean_types::List<MessageData>> {
    Ok(s.with_state(|st| st.issues().clone()))
}

/// `isDefEqI s t`: `Meta.isDefEqI`, cached by the terms' addresses.
#[lean_obj::lean_export("Lean.Meta.Sym.isDefEqI", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn is_def_eq_i(s: &mut SymM<'_>, a: Expr, b: Expr) -> Res<bool> {
    type Key = lean_types::Prod<ExprPtr, ExprPtr>;
    type DefEqCache = PersistentHashMap<Key, lean_types::Boxed<bool>>;
    let key = Key::new(ExprPtr::mk(a.clone()), ExprPtr::mk(b.clone()));
    if let Some(r) = s.with_state(|st| {
        DefEqCache::cast_ref(st.def_eq_i())
            .find(&key)
            .map(|r| r.get())
    }) {
        return Ok(r);
    }
    let r = crate::meta::meta_basic::exports::is_def_eq_i(meta(s), a, b)?;
    s.state().update(|st| {
        let cache =
            DefEqCache::from_obj(st.def_eq_i().clone()).insert(key, lean_types::Boxed::new(r));
        st.with_def_eq_i(cache.into_obj())
    });
    Ok(r)
}

/// `modify fun s => { s with share.set := f s.share.set }`, the set taken out of the state
/// first so `f` can update it in place.
pub fn modify_share_set(
    s: &mut SymM<'_>,
    f: impl FnOnce(crate::sym::alpha_share_common_safe::Set) -> crate::sym::alpha_share_common_safe::Set,
) {
    s.state().update(|st| {
        let share = st.share().clone();
        let st = st.with_share(empty_share_state());
        let set = crate::sym::alpha_share_common_safe::Set::from_obj(share.set().clone());
        drop(share);
        st.with_share(AlphaShareCommonState::mk(f(set).into_obj()))
    });
}

/// Lean's `panic` with the full message `msg` (`PANIC at <decl> <module>:<line>:<col>: …`):
/// printed (or aborting, under `LEAN_ABORT_ON_PANIC`) as compiled code does.
pub fn lean_panic(msg: &str) {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = slean_init::core_data::init::prelude::panic(&none, lean_obj::LString::new(msg));
}

/// `panic! msg` at a `SymM` type: the panic, then `SymM`'s `default`
/// (`throwError "<SymM default value>"`, the instance declared at the end of SymM.lean).
pub fn panic_default<T>(s: &mut SymM<'_>, msg: &str) -> Res<T> {
    lean_panic(msg);
    throw_error(s, crate::m!("<SymM default value>"))
}

/// `args[i]!` on an array of expressions: the element, or the out-of-bounds panic and
/// `default` (`.bvar 0`).
pub fn array_get_expr(args: &lean_obj::LArray<Expr>, i: usize) -> Expr {
    match args.get(i) {
        Some(e) => e.clone(),
        None => {
            lean_panic("Error: index out of bounds");
            Expr::bvar(Nat::small(0))
        }
    }
}

/// `e.fvarId!`: the free variable, or Lean's panic and `default` (the anonymous id).
pub fn fvar_id_bang(e: &Expr) -> lean_types::lean::expr::FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => {
            lean_panic("PANIC at Lean.Expr.fvarId! Lean.Expr:1056:14: fvar expected");
            lean_types::lean::expr::FVarId::mk(Name::anonymous())
        }
    }
}

/// `o.get!` on an option: the value, or Lean's panic and `default`.
pub fn option_get_bang<T: Value>(o: &lean_types::Option<T>, default: impl FnOnce() -> T) -> T {
    match o.get() {
        Some(v) => v.clone(),
        None => {
            lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
            default()
        }
    }
}

/// `(lctx.find? fvarId).get!.index`: the index of `fvarId`'s declaration (`default`'s 0, after
/// Lean's panic, when it is missing).
pub fn lctx_index_bang(
    lctx: &lean_types::lean::local_context::LocalContext,
    fvar_id: &lean_types::lean::expr::FVarId,
) -> Nat {
    let d = crate::data::vocab::local_context::find_q(lctx.clone(), fvar_id.clone());
    match d.get() {
        Some(d) => crate::data::vocab::local_context::index(d),
        None => {
            lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
            Nat::small(0)
        }
    }
}

/// Runs `k` with the `MetaM` context replaced by `ctx` (`withTheReader Meta.Context`), the
/// `SymM` layer unchanged.
pub fn with_meta_ctx_sym<R>(
    s: &mut SymM<'_>,
    ctx: &lean_types::lean::meta::basic::Context,
    k: impl FnOnce(&mut SymM<'_>) -> R,
) -> R {
    let mut s2 = s.map_inner(|m| m.rebind(ctx));
    k(&mut s2)
}

/// `withNewFVar fvar type k` (private in `Lean/Meta/Basic.lean`) in `SymM`, on the extended
/// context: `k fvar`, with `fvar` a new local instance when its type is a class.
fn with_new_fvar_sym<R>(
    s: &mut SymM<'_>,
    fvar: Expr,
    ty: Expr,
    k: impl FnOnce(&mut SymM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::{LocalDeclExt, MetaOps};
    match meta(s).is_class(ty)? {
        None => k(s, fvar),
        Some(class_name) => {
            let decl = meta(s).get_fvar_local_decl(&fvar)?;
            if decl.is_implementation_detail() {
                return k(s, fvar);
            }
            let m = meta(s);
            let insts = m.local_instances().clone().push(
                lean_types::lean::metavar_context::LocalInstance::mk(class_name, fvar.clone()),
            );
            let ctx = m.ctx().clone().with_local_instances(insts);
            with_meta_ctx_sym(s, &ctx, |s| k(s, fvar))
        }
    }
}

/// `withLocalDecl n bi type k` in `SymM` (`k` gets the free variable itself, unshared).
pub fn with_local_decl_sym<R>(
    s: &mut SymM<'_>,
    n: Name,
    bi: lean_types::lean::expr::BinderInfo,
    ty: Expr,
    k: impl FnOnce(&mut SymM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let m = meta(s);
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = crate::data::vocab::local_context::mk_local_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
    );
    let ctx = m.ctx().clone().with_lctx(lctx);
    let fvar = Expr::fvar(fvar_id);
    with_meta_ctx_sym(s, &ctx, |s| with_new_fvar_sym(s, fvar, ty, k))
}

/// `withLetDecl n type val k nondep` in `SymM` (`k` gets the free variable itself, unshared).
pub fn with_let_decl_sym<R>(
    s: &mut SymM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    k: impl FnOnce(&mut SymM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let m = meta(s);
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = crate::data::vocab::local_context::mk_let_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        val,
        nondep,
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
    );
    let ctx = m.ctx().clone().with_lctx(lctx);
    let fvar = Expr::fvar(fvar_id);
    with_meta_ctx_sym(s, &ctx, |s| with_new_fvar_sym(s, fvar, ty, k))
}

/// `profileitM Exception category opts x decl` in `SymM`: `x` timed under the profiler's
/// `category` (only called when the profiler is on).
pub fn profileit_sym<T: lean_obj::Value>(
    s: &mut SymM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    decl: Name,
    x: impl Fn(&mut SymM<'_>) -> Res<T> + Send + Sync + 'static,
) -> Res<T> {
    use lean_obj::closure::Closure;
    use lean_types::monad::SymFamily;
    let action = Closure::from_monadic_fn::<SymFamily>(0, move |s, _| match x(s) {
        Ok(v) => Ok(v.into_obj()),
        Err(e) => Err(e.into_obj()),
    });
    // The action applied to the handle's context arguments: an `EIO Exception T`. The action
    // crosses into `bind` marked multi-threaded (spec 003 FR13).
    let action = lean_obj::Shared::new(action);
    let n = <SymM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn(n + 1, move |mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(action.get().apply(args)))
    });
    let eio = bind
        .call(s, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    crate::data::util::profile::profileit_io_unsafe_as(
        &lean_obj::LString::new(category),
        opts,
        eio,
        decl,
    )
}

/// `withNewMCtxDepth x` in `SymM` (`allowLevelAssignments := false`): `x` one metavariable
/// depth deeper, the metavariable context and the postponed constraints restored afterwards.
pub(crate) fn with_new_mctx_depth_sym<R>(
    s: &mut SymM<'_>,
    x: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    let m = meta(s);
    let (saved_mctx, saved_postponed) =
        m.with_state(|ms| (ms.mctx().clone(), ms.postponed().clone()));
    m.state().update(|ms| {
        let mc = ms.mctx().clone();
        ms.with_mctx(crate::meta::imports::metavar_context_inc_depth(mc, false))
            .with_postponed(crate::core::rt::imports::persistent_array_empty())
    });
    let r = x(s);
    meta(s)
        .state()
        .update(|ms| ms.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

lean_obj::import! {
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_symm(r: &lean_obj::Obj) -> lean_obj::Obj = "lean_st_ref_get";
}

/// `isDebugEnabled._redArg`: the reduced form of [`is_debug_enabled`] on the `SymM` state
/// reference.
#[lean_obj::lean_export("Lean.Meta.Sym.isDebugEnabled._redArg", world, boxed)]
pub fn is_debug_enabled_red_arg(st: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::meta::sym::sym_m::{SymState, SymStateApi};
    let s = SymState::from_obj(st_ref_get_symm(st));
    lean_obj::closure::est_out(Ok(lean_obj::Obj::boxed(s.debug() as usize)))
}

// ----- Closed terms, built in Rust (spec 002 FR16)

/// `SymExtensionStateSpec := ⟨Unit, ⟨()⟩⟩` (the type is erased).
#[lean_obj::lean_export("Lean.Meta.Sym.SymExtensionStateSpec", module = "Lean.Meta.Sym.SymM")]
pub fn sym_extension_state_spec() -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, [lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0)], 0).finish()
}

/// `instInhabitedSymExtensionState := SymExtensionStateSpec.snd` (`()`).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.instInhabitedSymExtensionState",
    module = "Lean.Meta.Sym.SymM"
)]
pub fn inst_inhabited_sym_extension_state() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

// ----- `SymExtensions.mkInitialStates` and `SymM.run`.

/// `SymExtensions.mkInitialStates`: the initial state of every registered extension, each
/// extension's `mkInitial` run in order.
pub fn sym_extensions_mk_initial_states()
-> Result<lean_obj::LArray<lean_obj::Obj>, lean_types::init::system::io_error::Error> {
    use lean_types::lean::meta::sym::sym_m::{SymExtension, SymExtensionApi};
    let exts: lean_obj::LArray<SymExtension<lean_obj::Obj>> =
        lean_obj::Value::from_obj(lean_types::externs::init::system::st::r_ref_get_::<
            lean_obj::Obj,
            lean_obj::Obj,
        >(lean_types::init::system::st::Ref::cast_ref(
            crate::lean_globals::lean::meta::sym::sym_m::SYM_EXTENSIONS_REF.get(),
        )));
    let mut states = Vec::with_capacity(exts.len());
    for ext in exts.iter() {
        let mk_initial = lean_obj::closure::Closure::from_obj(ext.mk_initial().clone());
        match lean_obj::closure::decode_est_out(mk_initial.apply1(lean_obj::Obj::boxed(0))) {
            Ok(s) => states.push(s),
            Err(e) => return Err(lean_types::init::system::io_error::Error::from_obj(e)),
        }
    }
    Ok(lean_obj::LArray::from_vec(states))
}

/// `SymM.run x`: `x` from `MetaM`, over the pre-shared terms (`mkSharedExprs`, hash-consed into
/// the run's fresh state), the default configuration, `sym.debug` and the extensions' initial
/// states; the final state is dropped.
pub fn sym_m_run<R>(m: &mut MetaM<'_>, f: impl for<'b> FnOnce(&mut SymM<'b>) -> Res<R>) -> Res<R> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::sym::sym_m::{
        CanonState, CanonStateApi, ConfigApi, Context as SymCtx, ContextApi, SymState, SymStateApi,
    };
    let env = m.inner().env();
    let r = mk_shared_exprs(&ShareCtx::mk(env, false, false), empty_share_state());
    let (shared, share) = match r.view() {
        ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
        // The checks are disabled: hash-consing cannot fail.
        ResultView::Error { .. } | ResultView::_Phantom(..) => {
            unreachable!("mkSharedExprs runs with the checks disabled")
        }
    };
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    let debug = crate::core::rt::options::get_bool(&opts, OPT_SYM_DEBUG.get(), false);
    let extensions = match sym_extensions_mk_initial_states() {
        Ok(exts) => exts,
        // `MonadLift IO MetaM`: the error's text at the current reference.
        Err(e) => {
            let s = slean_init::system::init::system::io_error::to_string(e);
            let msg = crate::core::rt::message::of_format(crate::core::rt::message::format_text(s));
            return Err(Exception::error(m.inner().ref_(), msg));
        }
    };
    let ctx = SymCtx::mk(shared, Config::mk(true, true, true));
    let empty = || PersistentHashMap::<ExprPtr, Expr>::empty().into_obj();
    let canon = CanonState::mk(HashMap::empty(), HashMap::empty());
    // `State`'s `letValue` follows `proofInstInfoFVar`.
    let st = SymState::mk(
        share,
        empty(),
        empty(),
        empty(),
        empty(),
        empty(),
        empty(),
        empty(),
        empty(),
        extensions,
        lean_types::List::nil(),
        canon,
        empty(),
        debug,
    );
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |s| f(&mut s.reborrow()));
    r
}

/// `SymM.run x` for a compiled `x`.
#[lean_obj::lean_export("Lean.Meta.Sym.SymM.run", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn entry_sym_m_run(m: &mut MetaM<'_>, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    let x = lean_obj::closure::Closure::from_obj(x);
    sym_m_run(m, |s| x.call(s, Vec::new()).map_err(Exception::from_obj))
}

/// `SymExtensions.mkInitialStates`.
#[lean_obj::lean_export("Lean.Meta.Sym.SymExtensions.mkInitialStates", io, boxed)]
pub fn entry_sym_extensions_mk_initial_states()
-> Result<lean_obj::LArray<lean_obj::Obj>, lean_types::init::system::io_error::Error> {
    sym_extensions_mk_initial_states()
}

// ----- `unfoldReducible` and `foldProjs`: `Meta.transform` with Rust steps.

/// A `TransformStep` as slean-meta's transform step.
fn transform_step(t: TransformStep) -> crate::meta::transform::Step {
    use crate::meta::transform::Step;
    use lean_types::lean::meta::transform::TransformStepView;
    match t.view() {
        TransformStepView::Done { e } => Step::Done(e.clone()),
        TransformStepView::Visit { e } => Step::Visit(e.clone()),
        TransformStepView::Continue { e_q } => Step::Continue(e_q.get().cloned()),
        TransformStepView::_Phantom(..) => unreachable!(),
    }
}

/// `unfoldReducible e`: every unfold-reducible constant of `e` unfolded (`Meta.transform` with
/// `unfoldReducibleStep` before visiting each subterm).
pub fn unfold_reducible(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    if !is_unfold_reducible_target(m.inner_mut(), &e)? {
        return Ok(e);
    }
    crate::meta::transform::transform(
        m,
        &e,
        &mut |m, e| unfold_reducible_step(m, e.clone()).map(transform_step),
        &mut crate::meta::transform::meta_done,
        false,
        false,
    )
}

/// `foldProjs e`: every kernel projection of `e` folded into an application of its projection
/// function (`mkProjection` at default transparency, visited again since it may build new kernel
/// projections); one of a non-structure, or with an invalid field index, is left as is and
/// traced under `sym.issues`.
pub fn fold_projs(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    use crate::core::rt::message::{indent_expr, of_name, of_text};
    use crate::meta::basic::MetaOps;
    use crate::meta::transform::Step;
    use lean_types::lean::structure::StructureInfoApi;
    if !exists_subterm(&e, &mut |e| matches!(e.view(), ExprView::Proj { .. })) {
        return Ok(e);
    }
    let mut post = |m: &mut MetaM<'_>, e: &Expr| -> Res<Step> {
        let ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } = e.view()
        else {
            return Ok(Step::Done(e.clone()));
        };
        let env = m.inner().env();
        let Some(info) = crate::env::structure::get_structure_info_q(env, type_name.clone())
            .get()
            .cloned()
        else {
            crate::core::rt::trace::trace(m, CLS_SYM_ISSUES.get(), || {
                crate::m!(
                    "found `Expr.proj` but `",
                    of_name(type_name),
                    "` is not marked as structure",
                    indent_expr(e)
                )
            })?;
            return Ok(Step::Done(e.clone()));
        };
        let field = idx
            .to_u64()
            .and_then(|i| usize::try_from(i).ok())
            .and_then(|i| info.field_names().iter().nth(i).cloned());
        match field {
            Some(field_name) => {
                let p = m.with_transparency(
                    lean_types::init::meta_types::TransparencyMode::Default,
                    |m| crate::meta::app_builder::mk_projection(m, r#struct.clone(), &field_name),
                )?;
                Ok(Step::Visit(p))
            }
            None => {
                crate::core::rt::trace::trace(m, CLS_SYM_ISSUES.get(), || {
                    crate::m!(
                        "found `Expr.proj` with invalid field index `",
                        of_text(&idx.to_string()),
                        "`",
                        indent_expr(e)
                    )
                })?;
                Ok(Step::Done(e.clone()))
            }
        }
    };
    crate::meta::transform::transform(
        m,
        &e,
        &mut crate::meta::transform::meta_continue,
        &mut post,
        false,
        false,
    )
}

/// `unfoldReducible e`.
#[lean_obj::lean_export("Lean.Meta.Sym.unfoldReducible", boxed)]
pub fn entry_unfold_reducible(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    unfold_reducible(m, e)
}

/// `foldProjs e`.
#[lean_obj::lean_export("Lean.Meta.Sym.foldProjs", boxed)]
pub fn entry_fold_projs(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    fold_projs(m, e)
}

// ----- The extension states, `withNewIssueContext` and `runShareCommonM`.

/// `ext.getStateCore extensions` (`SymExtension.getStateCoreImpl`, private): the extension's
/// state, `extensions[ext.id]!` (the default state, after Lean's panic, when out of range).
pub fn sym_extension_get_state_core(
    ext: &lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
    extensions: &lean_obj::LArray<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_types::lean::meta::sym::sym_m::SymExtensionApi;
    let found = ext
        .id()
        .to_u64()
        .and_then(|i| usize::try_from(i).ok())
        .and_then(|i| extensions.get(i).cloned());
    match found {
        Some(st) => st,
        None => {
            lean_panic("Error: index out of bounds");
            // `instInhabitedSymExtensionState`'s `default`: `()`.
            lean_obj::Obj::boxed(0)
        }
    }
}

/// `ext.getState`: the extension's state in the current `SymM` state.
pub fn sym_extension_get_state(
    s: &mut SymM<'_>,
    ext: &lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_types::lean::meta::sym::sym_m::SymStateApi;
    let extensions = s.with_state(|st| st.extensions().clone());
    sym_extension_get_state_core(ext, &extensions)
}

/// `ext.modifyState f` (`SymExtension.modifyStateImpl`, private): the extension's state replaced
/// by `f` of it (`Array.modify`: nothing when out of range).
pub fn sym_extension_modify_state(
    s: &mut SymM<'_>,
    ext: &lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
    f: impl FnOnce(lean_obj::Obj) -> lean_obj::Obj,
) {
    use lean_types::lean::meta::sym::sym_m::{SymExtensionApi, SymStateApi};
    let Some(i) = ext.id().to_u64().and_then(|i| usize::try_from(i).ok()) else {
        return;
    };
    s.state().update(|st| {
        let exts = st.extensions().clone();
        match exts.get(i).cloned() {
            Some(old) => {
                // `Array.modify`: the slot emptied while `f` runs.
                let st = st.with_extensions(lean_obj::LArray::new());
                let exts = exts.set(i, lean_obj::Obj::boxed(0));
                let new = f(old);
                st.with_extensions(exts.set(i, new))
            }
            None => st,
        }
    });
}

/// `withNewIssueContext x`: `x` with an empty issue list, its issues then put before the saved
/// ones (also when `x` fails).
pub fn with_new_issue_context<R>(
    s: &mut SymM<'_>,
    f: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::sym::sym_m::SymStateApi;
    let saved = s.with_state(|st| st.issues().clone());
    s.state()
        .update(|st| st.with_issues(lean_types::List::nil()));
    let r = f(s);
    s.state().update(|st| {
        let issues: Vec<MessageData> = st.issues().iter().cloned().collect();
        let all = issues
            .into_iter()
            .rev()
            .fold(saved, |l, m| lean_types::List::cons(m, l));
        st.with_issues(all)
    });
    r
}

/// `SymExtension.getStateCoreImpl ext extensions`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.SymExtension.getStateCoreImpl", erased = [0], io, boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_sym_extension_get_state_core_impl(
    ext: &lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
    extensions: &lean_obj::LArray<lean_obj::Obj>,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(sym_extension_get_state_core(ext, extensions))
}

/// `ext.getState`.
#[lean_obj::lean_export("Lean.Meta.Sym.SymExtension.getState", erased = [0], boxed, red_arg(x1 borrowed, x3 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn entry_sym_extension_get_state(
    s: &mut SymM<'_>,
    ext: &lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
) -> Res<lean_obj::Obj> {
    Ok(sym_extension_get_state(s, ext))
}

/// `SymExtension.modifyStateImpl ext f` for a compiled `f`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.SymExtension.modifyStateImpl", erased = [0], boxed, red_arg(x1 borrowed, x2, x4 borrowed, void), red_arg_boxed)]
pub fn entry_sym_extension_modify_state_impl(
    s: &mut SymM<'_>,
    ext: &lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
    f: lean_obj::Obj,
) -> Res<()> {
    let f = lean_obj::closure::Closure::from_obj(f);
    sym_extension_modify_state(s, ext, |st| f.apply1(st));
    Ok(())
}

/// `withNewIssueContext x` for a compiled `x`.
#[lean_obj::lean_export("Lean.Meta.Sym.withNewIssueContext", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_with_new_issue_context(s: &mut SymM<'_>, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    let x = lean_obj::closure::Closure::from_obj(x);
    with_new_issue_context(s, |s| x.call(s, Vec::new()).map_err(Exception::from_obj))
}

/// `runShareCommonM k ctx` for a compiled `k`: `k ctx` on the hash-consing state (taken out of
/// the `SymM` state for the run), `.error cache` when a check fails.
#[lean_obj::lean_export("Lean.Meta.Sym.runShareCommonM", erased = [0], boxed, red_arg(x1, x2, x4 borrowed, void), red_arg_boxed)]
pub fn entry_run_share_common_m(
    s: &mut SymM<'_>,
    k: lean_obj::Obj,
    ctx: ShareCtx,
) -> Res<lean_types::init::prelude::Except<Cache, lean_obj::Obj>> {
    use lean_types::lean::meta::sym::sym_m::SymStateApi;
    let k = lean_obj::closure::Closure::from_obj(k);
    let mut share = None;
    s.state().update(|st| {
        share = Some(st.share().clone());
        st.with_share(empty_share_state())
    });
    let share = share.expect("the state was read");
    let r: EResult<Cache, AlphaShareCommonState, lean_obj::Obj> =
        lean_obj::Value::from_obj(k.apply2(ctx.into_obj(), share.into_obj()));
    let (r, share) = match r.view() {
        ResultView::Ok { a0, a1 } => (
            lean_types::init::prelude::Except::ok(a0.clone()),
            a1.clone(),
        ),
        ResultView::Error { a0, a1 } => (
            lean_types::init::prelude::Except::error(a0.clone()),
            a1.clone(),
        ),
        ResultView::_Phantom(..) => unreachable!(),
    };
    s.state().update(|st| st.with_share(share));
    Ok(r)
}

/// `registerSymExtension mkInitial`: a new extension, its index the number registered so far
/// (only during initialization).
pub fn register_sym_extension(
    mk_initial: lean_obj::Obj,
) -> Result<
    lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
    use lean_types::lean::meta::sym::sym_m::{SymExtension, SymExtensionApi};
    if !crate::data::util::importing_flag::initializing() {
        return Err(IoError::user_error(lean_obj::LString::new(
            "failed to register `Sym` extension, extensions can only be registered during initialization",
        )));
    }
    let r = lean_types::init::system::st::Ref::<lean_obj::Obj, lean_obj::LArray<lean_obj::Obj>>::cast_ref(
        crate::lean_globals::lean::meta::sym::sym_m::SYM_EXTENSIONS_REF.get(),
    );
    let id = lean_types::externs::init::system::st::r_ref_get_(r).len();
    let ext = SymExtension::<lean_obj::Obj>::mk(Nat::from_u64(id as u64), mk_initial);
    // `symExtensionsRef.modify fun exts => exts.push (unsafe unsafeCast ext)`
    let exts = lean_types::externs::init::system::st::r_ref_take(r);
    let _ = lean_types::externs::init::system::st::r_ref_put_(r, exts.push(ext.clone().into_obj()));
    Ok(ext)
}

/// `registerSymExtension mkInitial`.
#[lean_obj::lean_export("Lean.Meta.Sym.registerSymExtension", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn entry_register_sym_extension(
    mk_initial: lean_obj::Obj,
) -> Result<
    lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    register_sym_extension(mk_initial)
}

/// `registerSymExtension`'s `unsafe unsafeCast ext` (private): the extension itself.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.registerSymExtension.unsafe_1", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn entry_register_sym_extension_unsafe_1(
    ext: &lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj>,
) -> lean_types::lean::meta::sym::sym_m::SymExtension<lean_obj::Obj> {
    ext.clone()
}

// ----- `withoutFoldProjsCheck` and `withoutShareCommonChecks` (any `MonadWithReaderOf Context m`).

lean_obj::import! {
    /// `withoutFoldProjsCheck._redArg._lam_0`: the context modifier.
    pap fn without_fold_projs_check_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_withoutFoldProjsCheck___redArg___lam__0" / 1;
    /// `withoutShareCommonChecks._redArg._lam_0`: the context modifier.
    pap fn without_share_common_checks_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_withoutShareCommonChecks___redArg___lam__0" / 1;
}

/// `withTheReader Context f x` through the `MonadWithReaderOf Context m` dictionary `inst`.
fn with_the_reader(
    inst: lean_obj::Obj,
    f: lean_obj::closure::Closure,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let inst: lean_obj::closure::Closure = Value::from_obj(inst);
    inst.apply3(lean_obj::Obj::boxed(0), f.into_obj(), x)
}

/// `withoutFoldProjsCheck x` (its erased arguments dropped): `x` with `enforceFoldProjs` off.
#[lean_obj::lean_export("Lean.Meta.Sym.withoutFoldProjsCheck._redArg")]
pub fn without_fold_projs_check_red_arg(inst: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj {
    with_the_reader(inst, without_fold_projs_check_lam_pap(), x)
}

/// `withoutShareCommonChecks x` (its erased arguments dropped): `x` with `enforceFoldProjs` and
/// `enforceUnfoldReducible` off.
#[lean_obj::lean_export("Lean.Meta.Sym.withoutShareCommonChecks._redArg")]
pub fn without_share_common_checks_red_arg(inst: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj {
    with_the_reader(inst, without_share_common_checks_lam_pap(), x)
}

/// `withoutFoldProjsCheck._redArg._lam_0 ctx`: `{ ctx with config.enforceFoldProjs := false }`.
#[lean_obj::lean_export("Lean.Meta.Sym.withoutFoldProjsCheck._redArg._lam_0")]
pub fn without_fold_projs_check_lam_0(ctx: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::meta::sym::sym_m::{ConfigApi as _, Context, ContextApi as _};
    let ctx = Context::from_obj(ctx);
    let config = ctx.config().clone().with_enforce_fold_projs(false);
    ctx.with_config(config).into_obj()
}

/// `withoutShareCommonChecks._redArg._lam_0 ctx`: `{ ctx with config.enforceFoldProjs := false,
/// config.enforceUnfoldReducible := false }`.
#[lean_obj::lean_export("Lean.Meta.Sym.withoutShareCommonChecks._redArg._lam_0")]
pub fn without_share_common_checks_lam_0(ctx: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::meta::sym::sym_m::{ConfigApi as _, Context, ContextApi as _};
    let ctx = Context::from_obj(ctx);
    let config = ctx
        .config()
        .clone()
        .with_enforce_fold_projs(false)
        .with_enforce_unfold_reducible(false);
    ctx.with_config(config).into_obj()
}

/// `withoutFoldProjsCheck x`.
#[lean_obj::lean_export("Lean.Meta.Sym.withoutFoldProjsCheck", erased = [0, 1])]
pub fn without_fold_projs_check(
    inst: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    without_fold_projs_check_red_arg(lean_obj::Value::into_obj(inst), x)
}

/// `withoutShareCommonChecks x`.
#[lean_obj::lean_export("Lean.Meta.Sym.withoutShareCommonChecks", erased = [0, 1])]
pub fn without_share_common_checks(
    inst: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    without_share_common_checks_red_arg(lean_obj::Value::into_obj(inst), x)
}

/// `instance : Inhabited (SymM α) where default := throwError "<SymM default value>"`
/// (`Lean/Meta/Sym/SymM.lean`), its `_redArg` (the type erased): the action that throws it.
#[lean_obj::lean_export("Lean.Meta.Sym.instInhabitedSymM._redArg", world, boxed)]
pub fn inst_inhabited_sym_m_red_arg() -> lean_obj::Obj {
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::SymFamily>(vec![], 0, |s, _, _| {
        throw_error::<lean_obj::Obj>(s, crate::data::vocab::message::message_of_format(<lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::text(
            lean_obj::LString::new("<SymM default value>"),
        )))
        .map_err(lean_obj::Value::into_obj)
    })
    .into_obj()
}

/// `instInhabitedSymM α`.
#[lean_obj::lean_export("Lean.Meta.Sym.instInhabitedSymM", erased = [0])]
pub fn inst_inhabited_sym_m() -> lean_obj::Obj {
    inst_inhabited_sym_m_red_arg()
}

// ----- `reportIssue!` / `reportDbgIssue!`: their `MacroM` expanders. The quotations are the
// compiled ones' trees (`namespace Lean.Meta.Sym`, nothing open), each run in the macro's
// context: source info from its reference, identifiers under its main module and macro scope.

/// A quotation's context in `MacroM`.
struct MacroQuot {
    info: lean_types::init::prelude::SourceInfo,
    main_module: Name,
    scp: Nat,
}

impl MacroQuot {
    fn of(ctx: &lean_types::init::prelude::Context) -> Self {
        use lean_types::init::prelude::ContextApi as _;
        MacroQuot {
            info: slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false),
            main_module: ctx.quot_context().clone(),
            scp: ctx.curr_macro_scope().clone(),
        }
    }
    fn atom(&self, v: &str) -> lean_types::init::prelude::Syntax {
        lean_types::init::prelude::Syntax::atom(self.info.clone(), lean_obj::LString::new(v))
    }
    fn node(
        &self,
        kind: Name,
        args: Vec<lean_types::init::prelude::Syntax>,
    ) -> lean_types::init::prelude::Syntax {
        lean_types::init::prelude::Syntax::node(
            self.info.clone(),
            kind,
            lean_obj::LArray::from_vec(args),
        )
    }
    fn ident(
        &self,
        raw: &str,
        val: Name,
        pre: Vec<lean_types::init::prelude::Preresolved>,
    ) -> lean_types::init::prelude::Syntax {
        lean_types::init::prelude::Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                lean_obj::LString::new(raw),
            ),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.main_module.clone(),
                val,
                self.scp.clone(),
            ),
            lean_types::List::from_vec(pre),
        )
    }
}

fn pre_decl(parts: &[&str]) -> lean_types::init::prelude::Preresolved {
    use lean_types::init::prelude::PreresolvedApi as _;
    lean_types::init::prelude::Preresolved::decl(name_fresh(parts), lean_types::List::nil())
}

fn pre_namespace(parts: &[&str]) -> lean_types::init::prelude::Preresolved {
    use lean_types::init::prelude::PreresolvedApi as _;
    lean_types::init::prelude::Preresolved::namespace(name_fresh(parts))
}

/// The message: `` `(m! $s) `` for an interpolated string, else `` `(($s : MessageData)) ``.
fn report_message(
    q: &MacroQuot,
    s: lean_types::init::prelude::Syntax,
) -> lean_types::init::prelude::Syntax {
    let term = |k: &str| name_fresh(&["Lean", "Parser", "Term", k]);
    if slean_init::core_data::init::prelude::syntax_get_kind(s.clone())
        == names(&["interpolatedStrKind"])
    {
        return q.node(names(&["Lean", "termM!_"]), vec![q.atom("m!"), s]);
    }
    let hygiene = q.node(
        names(&["hygieneInfo"]),
        vec![q.ident(
            "",
            Name::anonymous(),
            vec![pre_namespace(&["Lean", "Meta", "Sym"])],
        )],
    );
    let ty = q.ident(
        "MessageData",
        names(&["MessageData"]),
        vec![
            pre_decl(&["Lean", "MessageData"]),
            pre_namespace(&["Lean", "MessageData"]),
        ],
    );
    q.node(
        term("typeAscription"),
        vec![
            q.node(term("hygienicLParen"), vec![q.atom("("), hygiene]),
            s,
            q.atom(":"),
            q.node(names(&["null"]), vec![ty]),
            q.atom(")"),
        ],
    )
}

/// `` `(doElem| Sym.f $msg) `` (`Sym.f` resolving to `Lean.Meta.Sym.f`).
fn report_do_elem(
    q: &MacroQuot,
    f: &str,
    msg: lean_types::init::prelude::Syntax,
) -> lean_types::init::prelude::Syntax {
    let term = |k: &str| name_fresh(&["Lean", "Parser", "Term", k]);
    let fun = q.ident(
        &format!("Sym.{f}"),
        name_fresh(&["Sym", f]),
        vec![pre_decl(&["Lean", "Meta", "Sym", f])],
    );
    q.node(
        term("doExpr"),
        vec![q.node(term("app"), vec![fun, q.node(names(&["null"]), vec![msg])])],
    )
}

fn expand_report(
    s: lean_types::init::prelude::Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
    f: &str,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    use lean_types::init::prelude::ResultApi as _;
    let msg = report_message(&MacroQuot::of(ctx), s);
    let r = report_do_elem(&MacroQuot::of(ctx), f, msg);
    lean_types::init::prelude::Result::ok(
        lean_types::init::prelude::TSyntax::from_obj(r.into_obj()),
        st,
    )
}

/// `expandReportIssueMacro s` (private): `Sym.reportIssueIfVerbose msg`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.expandReportIssueMacro",
    boxed
)]
pub fn expand_report_issue_macro(
    s: lean_types::init::prelude::Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    expand_report(s, ctx, st, "reportIssueIfVerbose")
}

/// `expandReportDbgIssueMacro s`: `Sym.reportDbgIssue msg`.
#[lean_obj::lean_export("Lean.Meta.Sym.expandReportDbgIssueMacro", boxed)]
pub fn expand_report_dbg_issue_macro(
    s: lean_types::init::prelude::Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    lean_types::init::prelude::TSyntax,
> {
    expand_report(s, ctx, st, "reportDbgIssue")
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "sym_m/derived.rs"]
pub mod derived;

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.doElemReportDbgIssue!__", module = "Lean.Meta.Sym.SymM")] pub c_l_lean_meta_sym_doelemreportdbgissue_x21 "Lean.Meta.Sym.doElemReportDbgIssue!__" = {
        let x_1 = c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_0 "Lean.Meta.Sym.doElemReportDbgIssue!__._closed_0" = {
        let x_1 = s("doElemReportDbgIssue!__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_1 "Lean.Meta.Sym.doElemReportDbgIssue!__._closed_1" = {
        let x_1 = c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_0();
        let x_2 = c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_7_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4();
        let x_3 = c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_6_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4();
        let x_4 = c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_5_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_2 "Lean.Meta.Sym.doElemReportDbgIssue!__._closed_2" = {
        let x_1 = s("reportDbgIssue!");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_3 "Lean.Meta.Sym.doElemReportDbgIssue!__._closed_3" = {
        let x_1 = c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_4 "Lean.Meta.Sym.doElemReportDbgIssue!__._closed_4" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_14();
        let x_2 = c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_3();
        let x_3 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_5 "Lean.Meta.Sym.doElemReportDbgIssue!__._closed_5" = {
        let x_1 = c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_4();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_sym_doelemreportdbgissue_x21_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.doElemReportIssue!__", module = "Lean.Meta.Sym.SymM")] pub c_l_lean_meta_sym_doelemreportissue_x21 "Lean.Meta.Sym.doElemReportIssue!__" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_16();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_0 "Lean.Meta.Sym.doElemReportIssue!__._closed_0" = {
        let x_1 = s("doElemReportIssue!__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_1 "Lean.Meta.Sym.doElemReportIssue!__._closed_1" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_0();
        let x_2 = c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_7_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4();
        let x_3 = c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_6_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4();
        let x_4 = c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_5_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_10 "Lean.Meta.Sym.doElemReportIssue!__._closed_10" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_11 "Lean.Meta.Sym.doElemReportIssue!__._closed_11" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_10();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_12 "Lean.Meta.Sym.doElemReportIssue!__._closed_12" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_11();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_13 "Lean.Meta.Sym.doElemReportIssue!__._closed_13" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_12();
        let x_2 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_9();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_14 "Lean.Meta.Sym.doElemReportIssue!__._closed_14" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_12();
        let x_2 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_13();
        let x_3 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_15 "Lean.Meta.Sym.doElemReportIssue!__._closed_15" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_14();
        let x_2 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_5();
        let x_3 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_16 "Lean.Meta.Sym.doElemReportIssue!__._closed_16" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_15();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_2 "Lean.Meta.Sym.doElemReportIssue!__._closed_2" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_3 "Lean.Meta.Sym.doElemReportIssue!__._closed_3" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_4 "Lean.Meta.Sym.doElemReportIssue!__._closed_4" = {
        let x_1 = s("reportIssue!");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_5 "Lean.Meta.Sym.doElemReportIssue!__._closed_5" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_6 "Lean.Meta.Sym.doElemReportIssue!__._closed_6" = {
        let x_1 = s("orelse");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_7 "Lean.Meta.Sym.doElemReportIssue!__._closed_7" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_8 "Lean.Meta.Sym.doElemReportIssue!__._closed_8" = {
        let x_1 = s("interpolatedStr");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_doelemreportissue_x21_00_closed_9 "Lean.Meta.Sym.doElemReportIssue!__._closed_9" = {
        let x_1 = c_l_lean_meta_sym_doelemreportissue_x21_00_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_5_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4 "_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.initFn._closed_5._@.Lean.Meta.Sym.SymM.3481378630._hygCtx._hyg.4" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_6_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4 "_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.initFn._closed_6._@.Lean.Meta.Sym.SymM.3481378630._hygCtx._hyg.4" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_sym_symm_0_lean_meta_sym_initfn_closed_7_00_x40_lean_meta_sym_symm_3481378630_hygctx_hyg_4 "_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.initFn._closed_7._@.Lean.Meta.Sym.SymM.3481378630._hygCtx._hyg.4" = {
        let x_1 = s("Sym");
        x_1
    } }
}
