//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/SymM.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the `SymM` monad's pre-shared terms, hash-consing (`shareCommon`,
//! `shareCommonInc`) with the unfolded-reducible and folded-projection invariants, the issue
//! tracker, and the address-keyed `isDefEqI` cache.
//!
//! Still Lean's (forwarded): `unfoldReducible` and `foldProjs` (`Meta.transform` with Lean
//! closures), `SymM.run`, `runShareCommonM` and `withNewIssueContext` (they take a monadic
//! action), the monad-generic `withoutFoldProjsCheck` and `withoutShareCommonChecks`, and the
//! `SymExtension` registry (`registerSymExtension`, `mkInitialStates`, `modifyState`). Rust code
//! runs the hash-consing actions directly ([`run_share_common`]).
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through
//! lean-calls; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::alpha_share_common_safe::{
    is_unfold_reducible_candidate, share_common_alpha, share_common_alpha_inc,
};
use crate::name;
use lean_calls::lean::meta::basic::is_def_eq_i as meta_is_def_eq_i;
use lean_calls::lean::meta::sym::sym_m::{fold_projs, unfold_reducible};
use lean_calls::lean::meta::whnf::unfold_definition_q;
use lean_containers::{HashMapExt, PersistentHashMapExt};
use lean_obj::{Nat, Value};
use lean_types::ProdApi;
use lean_types::init::prelude::{Name, Result as EResult, ResultView};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, TraceData};
use lean_types::lean::meta::sym::alpha_share_common::{AlphaShareCommonState, Context as ShareCtx};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::sym_m::{Config, SharedExprs};
use lean_types::lean::meta::transform::TransformStep;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CoreM, MetaM, SymM};
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::trace::TraceM;
use slean_core::rt::views::ExprExt;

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
pub fn unfold_reducible_step(m: &mut MetaM<'_>, e: Expr) -> Res<TransformStep> {
    let decl_name = match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => return Ok(TransformStep::r#continue(lean_types::Option::none())),
    };
    if !is_unfold_reducible_candidate(m.inner().env(), decl_name) {
        return Ok(TransformStep::r#continue(lean_types::Option::none()));
    }
    match unfold_definition_q(m, e, false)?.get() {
        Some(v) => Ok(TransformStep::visit(v.clone())),
        None => Ok(TransformStep::r#continue(lean_types::Option::none())),
    }
}

/// `e.find? p` (`Lean/Util/FindExpr.lean`) reduced to whether some subterm satisfies `p`:
/// every subterm is visited once (by address), in any order.
pub(crate) fn exists_subterm(e: &Expr, p: &mut impl FnMut(&Expr) -> bool) -> bool {
    let mut seen = std::collections::HashSet::new();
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
    use lean_containers::PersistentHashSetExt;
    type Set = lean_types::lean::data::persistent_hash_set::PersistentHashSet<
        lean_types::lean::meta::sym::alpha_share_common::AlphaKey,
    >;
    AlphaShareCommonState::mk(Set::empty().into_obj())
}

/// `mkSharedExprs` (private): the pre-shared terms, on its `AlphaShareCommonM` result.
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
        let nat_z_expr = shared(lean_calls::lean::expr::mk_nat_lit(Nat::small(0)))?;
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
pub fn get_shared_exprs(s: &mut SymM<'_>) -> Res<SharedExprs> {
    Ok(s.ctx().shared_exprs().clone())
}

/// `getTrueExpr`.
pub fn get_true_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().true_expr().clone())
}

/// `isTrueExpr e`.
pub fn is_true_expr(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(e.ptr_eq(s.ctx().shared_exprs().true_expr()))
}

/// `getFalseExpr`.
pub fn get_false_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().false_expr().clone())
}

/// `isFalseExpr e`.
pub fn is_false_expr(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(e.ptr_eq(s.ctx().shared_exprs().false_expr()))
}

/// `getBoolTrueExpr`.
pub fn get_bool_true_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().btrue_expr().clone())
}

/// `isBoolTrueExpr e`.
pub fn is_bool_true_expr(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(e.ptr_eq(s.ctx().shared_exprs().btrue_expr()))
}

/// `getBoolFalseExpr`.
pub fn get_bool_false_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().bfalse_expr().clone())
}

/// `isBoolFalseExpr e`.
pub fn is_bool_false_expr(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    Ok(e.ptr_eq(s.ctx().shared_exprs().bfalse_expr()))
}

/// `getNatZeroExpr`.
pub fn get_nat_zero_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().nat_z_expr().clone())
}

/// `getOrderingEqExpr`.
pub fn get_ordering_eq_expr(s: &mut SymM<'_>) -> Res<Expr> {
    Ok(s.ctx().shared_exprs().ord_eq_expr().clone())
}

/// `getIntExpr`.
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
pub fn checked_share_ctx(s: &mut SymM<'_>) -> Res<ShareCtx> {
    let config = s.ctx().config();
    Ok(ShareCtx::mk(
        get_env(s),
        config.enforce_unfold_reducible(),
        config.enforce_fold_projs(),
    ))
}

/// `repairShareViolation e` (private): restores the `SymM` invariants of the configuration.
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
pub fn share_common_without_checks(s: &mut SymM<'_>, e: Expr, cache: Cache) -> Res<Expr> {
    let ctx = unchecked_share_ctx(s);
    match run_share_common(s, |st| share_common_alpha(e, cache, &ctx, st)) {
        Ok(e) => Ok(e),
        // `unreachable!`: no check fails when they are disabled.
        Err(_) => crate::sym_m::panic_unreachable(),
    }
}

/// `unreachable!` in `SymM`: Lean's panic message, then `default` (an error).
fn panic_unreachable<T>() -> Res<T> {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = lean_calls::init::prelude::panic::<lean_obj::Obj>(
        &none,
        lean_obj::LString::new(
            "PANIC at Lean.Meta.Sym.shareCommonWithoutChecks Lean.Meta.Sym.SymM:399:16: unreachable code has been reached",
        ),
    );
    Err(lean_calls::lean::exception::INST_INHABITED_EXCEPTION
        .get()
        .default()
        .clone())
}

/// `repairAndShare e cache` (private): after a check violation, repairs `e` and hash-conses it
/// again without checks.
pub fn repair_and_share(s: &mut SymM<'_>, e: Expr, cache: Cache) -> Res<Expr> {
    if e.loose_bvar_range() > 0 {
        let msg = slean_core::m!(
            "internal error, expression has loose bound variables at `shareCommon`",
            slean_core::rt::message::indent_expr(&e)
        );
        return throw_error(s, msg);
    }
    let e = repair_share_violation(s, e)?;
    share_common_without_checks(s, e, cache)
}

/// `shareCommon e`: `e` maximally shared, the configuration's invariants restored.
pub fn share_common(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    let ctx = checked_share_ctx(s)?;
    let e2 = e.clone();
    match run_share_common(s, |st| share_common_alpha(e2, Cache::empty(), &ctx, st)) {
        Ok(r) => Ok(r),
        Err(cache) => repair_and_share(s, e, cache),
    }
}

/// `shareCommonInc e`: incremental hash-consing of `e`, built from shared subterms.
pub fn share_common_inc(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    let ctx = checked_share_ctx(s)?;
    let e2 = e.clone();
    match run_share_common(s, |st| share_common_alpha_inc(e2, &ctx, st)) {
        Ok(r) => Ok(r),
        Err(_) => repair_and_share(s, e, Cache::empty()),
    }
}

/// `share e` (`shareCommonInc`).
pub fn share(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    share_common_inc(s, e)
}

/// `isDebugEnabled`: `sym.debug` was set when the `SymM` block started.
pub fn is_debug_enabled(s: &mut SymM<'_>) -> Res<bool> {
    Ok(s.with_state(|st| st.debug()))
}

/// `getConfig`.
pub fn get_config(s: &mut SymM<'_>) -> Res<Config> {
    Ok(s.ctx().config().clone())
}

/// `reportIssue msg`: records `msg` (with its message context) as an issue, and traces it.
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
    slean_core::rt::trace::trace(meta(s), CLS_SYM_ISSUES.get(), || msg)?;
    Ok(())
}

/// `reportIssueIfVerbose msg`.
pub fn report_issue_if_verbose(s: &mut SymM<'_>, msg: MessageData) -> Res<()> {
    if s.ctx().config().verbose() {
        report_issue(s, msg)?;
    }
    Ok(())
}

/// `reportDbgIssue msg`: an issue only when `verbose` and the `sym.debug` option are set.
pub fn report_dbg_issue(s: &mut SymM<'_>, msg: MessageData) -> Res<()> {
    if s.ctx().config().verbose()
        && slean_core::rt::options::get_bool(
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
pub fn get_issues(s: &mut SymM<'_>) -> Res<lean_types::List<MessageData>> {
    Ok(s.with_state(|st| st.issues().clone()))
}

/// `isDefEqI s t`: `Meta.isDefEqI`, cached by the terms' addresses.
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
    let r = meta_is_def_eq_i(meta(s), a, b)?;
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
    f: impl FnOnce(crate::alpha_share_common_safe::Set) -> crate::alpha_share_common_safe::Set,
) {
    s.state().update(|st| {
        let share = st.share().clone();
        let st = st.with_share(empty_share_state());
        let set = crate::alpha_share_common_safe::Set::from_obj(share.set().clone());
        drop(share);
        st.with_share(AlphaShareCommonState::mk(f(set).into_obj()))
    });
}

/// Lean's `panic` with the full message `msg` (`PANIC at <decl> <module>:<line>:<col>: …`):
/// printed (or aborting, under `LEAN_ABORT_ON_PANIC`) as compiled code does.
pub fn lean_panic(msg: &str) {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = lean_calls::init::prelude::panic::<lean_obj::Obj>(&none, lean_obj::LString::new(msg));
}

/// `panic! msg` at a `SymM` type: the panic, then `SymM`'s `default`
/// (`throwError "<SymM default value>"`, the instance declared at the end of SymM.lean).
pub fn panic_default<T>(s: &mut SymM<'_>, msg: &str) -> Res<T> {
    lean_panic(msg);
    throw_error(s, slean_core::m!("<SymM default value>"))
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
            lean_panic("PANIC at Lean.Expr.fvarId! Lean.Expr:1013:14: fvar expected");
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
    let d = lean_calls::lean::local_context::find_q(lctx.clone(), fvar_id.clone());
    match d.get() {
        Some(d) => lean_calls::lean::local_context::index(d),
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
    use slean_meta::basic::{LocalDeclExt, MetaOps};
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
    use slean_meta::basic::MetaOps;
    let m = meta(s);
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = lean_calls::lean::local_context::mk_local_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        bi as u8,
        0,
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
    use slean_meta::basic::MetaOps;
    let m = meta(s);
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = lean_calls::lean::local_context::mk_let_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        val,
        nondep,
        0,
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
    x: impl Fn(&mut SymM<'_>) -> Res<T> + 'static,
) -> Res<T> {
    use lean_obj::closure::Closure;
    use lean_types::monad::SymFamily;
    let action = Closure::from_monadic_fn::<SymFamily>(0, move |s, _| match x(s) {
        Ok(v) => Ok(v.into_obj()),
        Err(e) => Err(e.into_obj()),
    });
    // The action applied to the handle's context arguments: an `EIO Exception T`.
    let n = <SymM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn(n + 1, move |mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(action.apply(args)))
    });
    let eio = bind
        .call(s, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    lean_calls::lean::util::profile::profileit_io_unsafe(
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
        ms.with_mctx(slean_meta::imports::metavar_context_inc_depth(mc, false))
            .with_postponed(slean_core::rt::imports::persistent_array_empty())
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
pub fn is_debug_enabled_red_arg(st: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::meta::sym::sym_m::{SymState, SymStateApi};
    let s = SymState::from_obj(st_ref_get_symm(st));
    lean_obj::closure::est_out(Ok(lean_obj::Obj::boxed(s.debug() as usize)))
}

// ----- Inhabited instances and closed terms, built in Rust (spec 002 FR16)

/// `instInhabitedConfig.default`: `{}` (every flag `true`).
pub fn inst_inhabited_config_default() -> lean_types::lean::meta::sym::sym_m::Config {
    use lean_types::lean::meta::sym::sym_m::ConfigApi;
    lean_types::lean::meta::sym::sym_m::Config::mk(true, true, true)
}

/// `instInhabitedConfig`.
pub fn inst_inhabited_config() -> lean_types::lean::meta::sym::sym_m::Config {
    inst_inhabited_config_default()
}

/// `instInhabitedProofInstArgInfo.default`: neither a proof nor an instance.
pub fn inst_inhabited_proof_inst_arg_info_default()
-> lean_types::lean::meta::sym::sym_m::ProofInstArgInfo {
    use lean_types::lean::meta::sym::sym_m::ProofInstArgInfoApi;
    lean_types::lean::meta::sym::sym_m::ProofInstArgInfo::mk(false, false)
}

/// `instInhabitedProofInstArgInfo`.
pub fn inst_inhabited_proof_inst_arg_info() -> lean_types::lean::meta::sym::sym_m::ProofInstArgInfo
{
    inst_inhabited_proof_inst_arg_info_default()
}

/// `instInhabitedProofInstInfo.default`: no arguments.
pub fn inst_inhabited_proof_inst_info_default() -> lean_types::lean::meta::sym::sym_m::ProofInstInfo
{
    use lean_types::lean::meta::sym::sym_m::ProofInstInfoApi;
    lean_types::lean::meta::sym::sym_m::ProofInstInfo::mk(lean_obj::LArray::from_vec(Vec::new()))
}

/// `instInhabitedProofInstInfo`.
pub fn inst_inhabited_proof_inst_info() -> lean_types::lean::meta::sym::sym_m::ProofInstInfo {
    inst_inhabited_proof_inst_info_default()
}

/// `SymExtensionStateSpec := ⟨Unit, ⟨()⟩⟩` (the type is erased).
pub fn sym_extension_state_spec() -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, [lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0)], 0).finish()
}

/// `instInhabitedSymExtensionState := SymExtensionStateSpec.snd` (`()`).
pub fn inst_inhabited_sym_extension_state() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}
