//! Metavariable assignment of Meta's unifier (Lean v4.36.0's `src/Lean/Meta/ExprDefEq.lean`:
//! `processAssignment`, `processAssignment'`, `processAssignmentFOApprox`, `checkAssignment` and
//! `CheckAssignmentQuick`, `typeOccursCheck`, `mkLambdaFVarsWithLetDeps`, `checkTypesAndAssign`,
//! `isDefEqMVarSelf`; Copyright (c) 2019 Microsoft Corporation, Apache 2.0) over the native
//! metavariable context. What would make an auxiliary metavariable (constant approximation,
//! `elimMVarDeps`, context approximation) or synthesize an instance declines.

use crate::Checker;
use crate::ctx::FOREIGN_FVAR;
use crate::defeq::{
    LB, check_point, implicit_config_traced, infer_type_config, instances_config, is_def_eq_args,
    is_expr_def_eq_aux,
};
use crate::synth::{open_binders, scoped};
use crate::{ArenaCtx, beta_rev, decline, inst};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_kernel::R;
use slean_term::{ExprId, ExprView, FVarId, Terms as _, TermsMut as _};

/// The code of the free variable `e` in a local context ([`crate::MVarDecl::lctx`]): a foreign
/// variable's index, or a checker's own variable's with [`crate::LOCAL_FVAR`].
pub(crate) fn lctx_code<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<u32> {
    match chk.st.expr_view(e) {
        ExprView::FVar(FVarId(i)) if i & FOREIGN_FVAR != 0 => Some(i & !FOREIGN_FVAR),
        ExprView::FVar(FVarId(i)) => Some(crate::LOCAL_FVAR | i),
        _ => None,
    }
}

/// The free variable of the local-context code `c` ([`lctx_code`]).
pub(crate) fn of_lctx_code<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: u32) -> ExprId {
    if c & crate::LOCAL_FVAR != 0 {
        chk.st.mk_fvar(FVarId(c & !crate::LOCAL_FVAR))
    } else {
        chk.st.mk_fvar(FVarId(FOREIGN_FVAR | c))
    }
}

/// Whether the free variable `e` is in the local context of the metavariable declared at `idx`.
fn in_mvar_lctx<C: ArenaCtx>(chk: &Checker<'_, C>, idx: usize, e: ExprId) -> bool {
    lctx_code(chk, e).is_some_and(|k| chk.ctx.mctx().decls()[idx].lctx.contains(&k))
}

/// `simpAssignmentArg arg`: instantiated when its head has metavariables, then without metadata
/// and with `let` variables replaced by their values.
fn simp_assignment_arg<C: ArenaCtx>(chk: &mut Checker<'_, C>, arg: ExprId) -> R<ExprId> {
    let head = chk.st.app_head(arg);
    let mut e = if chk.st.expr(head).has_expr_mvar() {
        inst(chk, arg)
    } else {
        arg
    };
    loop {
        match chk.st.expr_view(e) {
            ExprView::MData(_, x) => e = x,
            // `FVarId.getValue?`: a `have` has none (`LocalDecl.value?`, `allowNondep := false`).
            ExprView::FVar(_) => {
                C::declared_fvar(chk, e)?;
                match chk.local_decl(e).and_then(|d| d.value) {
                    Some(v) => e = v,
                    None => return Ok(e),
                }
            }
            _ => return Ok(e),
        }
    }
}

/// spec 001 FR5: the heartbeats of a walk Lean runs in `StateM` over a hash set or map of the
/// nodes it has seen (`PtrSet Expr` in `CheckAssignmentQuick` and `typeOccursCheck`, `ExprSet` in
/// `occursCheck`, `CheckAssignment`'s `ExprStructMap` cache), which the engine keeps in a Rust set
/// and does not allocate for: each node Lean records costs it at least two small objects (the
/// bucket's `AssocList.cons` and the visit's `(result, state)` pair), so `n` recorded nodes charge
/// `2 n`, as the port's walks do (slean-lean's `charge_visited`).
fn charge_visited<C: ArenaCtx>(chk: &Checker<'_, C>, n: usize) {
    chk.ctx.charge_heartbeats(2 * n as u64);
}

/// `occursCheck mvar e`: whether `mvar` occurs neither in `e` nor in what the assigned and
/// delayed-assigned metavariables of `e` stand for. The term is walked as it is: `?α` occurs in
/// `(fun _ : ?α => s) a`, though not in the `s` it instantiates to.
pub(crate) fn occurs_check<C: ArenaCtx>(chk: &mut Checker<'_, C>, mvar: ExprId, e: ExprId) -> bool {
    let mut stack = vec![e];
    let mut seen = crate::LazySeen::new();
    let mut visited = 0;
    let r = 'walk: loop {
        let Some(y) = stack.pop() else {
            break true;
        };
        if !chk.st.expr(y).has_expr_mvar() || !seen.first(y) {
            continue;
        }
        visited += 1;
        match chk.st.expr_view(y) {
            ExprView::MVar(_) => {
                let mut m = y;
                loop {
                    if m == mvar {
                        break 'walk false;
                    }
                    crate::ensure_mvar(chk, m);
                    let mctx = chk.ctx.mctx();
                    if let Some(v) = mctx.value(m) {
                        stack.push(v);
                        break;
                    }
                    match mctx.delayed(m) {
                        Some(d) => m = d.pending,
                        None => break,
                    }
                }
            }
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                stack.push(t);
                stack.push(b);
            }
            ExprView::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, z) | ExprView::Proj(_, _, z) => stack.push(z),
            _ => {}
        }
    };
    charge_visited(chk, visited);
    r
}

/// The unassigned metavariables of `e` (instantiated).
fn mvars_of<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    let mut seen = crate::LazySeen::new();
    let mut visited = 0;
    while let Some(y) = stack.pop() {
        if !chk.st.expr(y).has_expr_mvar() || !seen.first(y) {
            continue;
        }
        visited += 1;
        match chk.st.expr_view(y) {
            ExprView::MVar(_) => out.push(y),
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                stack.push(t);
                stack.push(b);
            }
            ExprView::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, z) | ExprView::Proj(_, _, z) => stack.push(z),
            _ => {}
        }
    }
    // `typeOccursCheck`'s walk over the assigned value.
    charge_visited(chk, visited);
    out
}

/// The outcome of `checkAssignment`.
enum Checked {
    Ok(ExprId),
    Fail,
}

/// Why `CheckAssignment.check` failed: `outOfScopeExceptionId` (a free variable out of the
/// metavariable's scope) or `checkAssignmentExceptionId`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckFail {
    OutOfScope,
    Failure,
}

type CR = Result<ExprId, CheckFail>;

/// `CheckAssignment.Context`, with the state's cache.
struct CheckCtx {
    idx: usize,
    mvar: ExprId,
    fvars: Vec<ExprId>,
    has_ctx_locals: bool,
    cache: FxHashMap<ExprId, ExprId>,
}

/// `checkAssignment mvar xs v`: `v`, possibly fixed (out-of-scope `let` variables unfolded,
/// metavariables with larger local contexts replaced by auxiliary ones), if `?m := fun xs => v`
/// is a valid assignment.
fn check_assignment<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    idx: usize,
    mvar: ExprId,
    xs: &[ExprId],
    v: ExprId,
) -> R<Checked> {
    for &x in xs {
        let ty = crate::infer::infer_type(chk, x)?;
        if !occurs_check(chk, mvar, ty) {
            return Ok(Checked::Fail);
        }
    }
    if !chk.st.expr(v).has_expr_mvar() && !chk.st.expr(v).has_fvar() {
        return Ok(Checked::Ok(v));
    }
    let has_ctx_locals = xs.iter().any(|&x| in_mvar_lctx(chk, idx, x));
    let v = if check_assignment_quick(chk, idx, mvar, xs, has_ctx_locals, v) {
        v
    } else {
        let vi = inst(chk, v);
        match check_assignment_aux(chk, idx, mvar, xs, has_ctx_locals, vi)? {
            Some(w) => w,
            None => return Ok(Checked::Fail),
        }
    };
    // `typeOccursCheck`: `?m` in the type of none of `v`'s metavariables, each of them declared.
    for m in mvars_of(chk, v) {
        crate::ensure_mvar(chk, m);
        let ty = chk.ctx.mctx().decl(m).map(|d| d.ty);
        if !ty.is_some_and(|ty| occurs_check(chk, mvar, ty)) {
            return Ok(Checked::Fail);
        }
    }
    Ok(Checked::Ok(v))
}

/// The local-context codes of the free variables `xs` ([`lctx_code`]).
fn lctx_codes<C: ArenaCtx>(chk: &Checker<'_, C>, xs: &[ExprId]) -> Vec<u32> {
    xs.iter().filter_map(|&x| lctx_code(chk, x)).collect()
}

/// `CheckAssignmentQuick.check`: `true` when `v` needs no fixing; `false` asks the full check.
fn check_assignment_quick<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    idx: usize,
    mvar: ExprId,
    xs: &[ExprId],
    has_ctx_locals: bool,
    v: ExprId,
) -> bool {
    let except = lctx_codes(chk, xs);
    let mut visited = 0;
    let r =
        check_assignment_quick_walk(chk, idx, mvar, xs, has_ctx_locals, v, &except, &mut visited);
    charge_visited(chk, visited);
    r
}

/// [`check_assignment_quick`]'s walk, counting the nodes it records in `visited`.
#[allow(clippy::too_many_arguments)]
fn check_assignment_quick_walk<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    idx: usize,
    mvar: ExprId,
    xs: &[ExprId],
    has_ctx_locals: bool,
    v: ExprId,
    except: &[u32],
    visited: &mut usize,
) -> bool {
    let mut stack = vec![v];
    let mut seen = crate::LazySeen::new();
    while let Some(y) = stack.pop() {
        if (!chk.st.expr(y).has_expr_mvar() && !chk.st.expr(y).has_fvar()) || !seen.first(y) {
            continue;
        }
        *visited += 1;
        match chk.st.expr_view(y) {
            ExprView::MData(_, z) | ExprView::Proj(_, _, z) => stack.push(z),
            ExprView::App(f, a) => {
                stack.push(a);
                stack.push(f);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                stack.push(b);
                stack.push(t);
            }
            ExprView::Let(_, t, x, b, _) => {
                stack.push(b);
                stack.push(x);
                stack.push(t);
            }
            ExprView::FVar(_) => {
                if in_mvar_lctx(chk, idx, y) {
                    continue;
                }
                if chk.is_let_fvar(y) {
                    return false;
                }
                if xs.contains(&y) {
                    continue;
                }
                return false;
            }
            ExprView::MVar(_) => {
                crate::ensure_mvar(chk, y);
                let mctx = chk.ctx.mctx();
                if mctx.value(y).is_some() || y == mvar || mctx.is_delayed_assigned(y) {
                    return false;
                }
                let Some(d) = mctx.decl(y) else {
                    return false;
                };
                if has_ctx_locals {
                    return false;
                }
                let target = &mctx.decls()[idx].lctx;
                if !crate::MCtx::lctx_sub_prefix(&d.lctx, target, except) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

/// `CheckAssignment.checkAssignmentAux mvar fvars hasCtxLocals v`: `CheckAssignment.check v`,
/// `None` on its failures.
fn check_assignment_aux<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    idx: usize,
    mvar: ExprId,
    xs: &[ExprId],
    has_ctx_locals: bool,
    v: ExprId,
) -> R<Option<ExprId>> {
    let mut cc = CheckCtx {
        idx,
        mvar,
        fvars: xs.to_vec(),
        has_ctx_locals,
        cache: FxHashMap::default(),
    };
    let r = check(chk, &mut cc, v);
    charge_visited(chk, cc.cache.len());
    Ok(r?.ok())
}

/// `CheckAssignment.check e`
fn check<C: ArenaCtx>(chk: &mut Checker<'_, C>, cc: &mut CheckCtx, e: ExprId) -> R<CR> {
    if !chk.st.expr(e).has_expr_mvar() && !chk.st.expr(e).has_fvar() {
        return Ok(Ok(e));
    }
    if let Some(&r) = cc.cache.get(&e) {
        return Ok(Ok(r));
    }
    macro_rules! go {
        ($x:expr) => {
            match check(chk, cc, $x)? {
                Ok(r) => r,
                Err(f) => return Ok(Err(f)),
            }
        };
    }
    let r = match chk.st.expr_view(e) {
        ExprView::MData(m, b) => {
            let b = go!(b);
            chk.st.mk_mdata(m, b)
        }
        ExprView::Proj(sn, i, b) => {
            let b = go!(b);
            chk.st.mk_proj(sn, i, b)
        }
        ExprView::Lam(n, d, b, bi) => {
            let d = go!(d);
            let b = go!(b);
            chk.st.mk_lam(n, d, b, bi)
        }
        ExprView::Pi(n, d, b, bi) => {
            let d = go!(d);
            let b = go!(b);
            chk.st.mk_pi(n, d, b, bi)
        }
        ExprView::Let(n, t, v, b, nd) => {
            let t = go!(t);
            let v = go!(v);
            let b = go!(b);
            chk.st.mk_let(n, t, v, b, nd)
        }
        ExprView::FVar(_) => match check_fvar(chk, cc, e)? {
            Ok(r) => r,
            Err(f) => return Ok(Err(f)),
        },
        ExprView::MVar(_) => match check_mvar(chk, cc, e)? {
            Ok(r) => r,
            Err(f) => return Ok(Err(f)),
        },
        ExprView::App(..) => match check_app(chk, cc, e)? {
            Ok(r) => r,
            // A beta redex is reduced and tried again (`?m := (fun _ => A) a`, `a` out of scope).
            Err(f) => {
                let h = chk.st.app_head(e);
                if !is_head_beta_target_fn(chk, h) {
                    return Ok(Err(f));
                }
                let hb = head_beta(chk, e);
                match check_app(chk, cc, hb)? {
                    Ok(r) => r,
                    Err(f) => return Ok(Err(f)),
                }
            }
        },
        _ => e,
    };
    cc.cache.insert(e, r);
    Ok(Ok(r))
}

/// `CheckAssignment.checkFVar x`
fn check_fvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, cc: &mut CheckCtx, x: ExprId) -> R<CR> {
    if in_mvar_lctx(chk, cc.idx, x) {
        return Ok(Ok(x));
    }
    if chk.is_let_fvar(x)
        && let Some(v) = chk.local_decl(x).and_then(|d| d.value)
    {
        return check(chk, cc, v);
    }
    if cc.fvars.contains(&x) {
        return Ok(Ok(x));
    }
    Ok(Err(CheckFail::OutOfScope))
}

/// `findLocalDeclDependsOn` for the free variable `x` of the local context `lctx`: whether its type (or value) mentions one
/// of `erased`, or an unassigned metavariable whose local context has one.
fn local_decl_depends_on<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    lctx: &crate::Lctx,
    x: ExprId,
    erased: &[u32],
) -> bool {
    let Some(d) = C::local_decl_in(chk, lctx, x) else {
        return false;
    };
    // `generalizeNondepLet := true`, the default both callers keep (`CheckAssignment.checkMVar`
    // and `MkBinding.collectForwardDeps`): a nondependent `let`'s value, which its declaration here
    // doesn't have, is ignored, as the binder it becomes is a `fun`/`∀`. A `do` block's join point
    // `__do_jp` is one, whose value (the continuation) mentions the block's earlier variables.
    let mut stack: Vec<ExprId> = std::iter::once(d.ty).chain(d.value).collect();
    let mut seen = crate::LazySeen::new();
    while let Some(y) = stack.pop() {
        if (!chk.st.expr(y).has_expr_mvar() && !chk.st.expr(y).has_fvar()) || !seen.first(y) {
            continue;
        }
        match chk.st.expr_view(y) {
            ExprView::FVar(_) => {
                if lctx_code(chk, y).is_some_and(|k| erased.contains(&k)) {
                    return true;
                }
            }
            ExprView::MVar(_) => {
                crate::ensure_mvar(chk, y);
                match chk.ctx.mctx().value(y) {
                    Some(v) => stack.push(v),
                    None => {
                        if chk
                            .ctx
                            .mctx()
                            .decl(y)
                            .is_some_and(|d| d.lctx.iter().any(|k| erased.contains(k)))
                        {
                            return true;
                        }
                    }
                }
            }
            ExprView::MData(_, z) | ExprView::Proj(_, _, z) => stack.push(z),
            ExprView::App(..) => {
                // `DependsOn.visitMain`: at a metavariable applied, what it is instantiated to.
                let mut args = Vec::new();
                let f = chk.st.app_spine(y, &mut args);
                if matches!(chk.st.expr_view(f), ExprView::MVar(_)) {
                    let y2 = inst(chk, y);
                    if chk.st.app_head(y2) != f {
                        stack.push(y2);
                        continue;
                    }
                }
                stack.push(f);
                stack.append(&mut args);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                stack.push(t);
                stack.push(b);
            }
            ExprView::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            _ => {}
        }
    }
    false
}

/// `CheckAssignment.checkMVar m`
fn check_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, cc: &mut CheckCtx, m: ExprId) -> R<CR> {
    if m == cc.mvar {
        return Ok(Err(CheckFail::Failure));
    }
    crate::ensure_mvar(chk, m);
    if let Some(v) = chk.ctx.mctx().value(m) {
        return check(chk, cc, v);
    }
    if chk.ctx.mctx().decl(m).is_none() {
        C::decode_mvar(chk, m);
    }
    // `mvarId.findDecl?`, else `throwUnknownMVar mvarId`.
    let Some(d) = chk.ctx.mctx().decl(m).cloned() else {
        let why = "checkAssignment: an unknown metavariable";
        return crate::infer::fail(chk, crate::InferFailure::UnknownMVar(m), why);
    };
    if cc.has_ctx_locals {
        return Ok(Err(CheckFail::Failure));
    }
    if let Some(da) = chk.ctx.mctx().delayed(m).cloned()
        && !occurs_check(chk, cc.mvar, da.pending)
    {
        return Ok(Err(CheckFail::Failure));
    }
    let target = chk.ctx.mctx().decls()[cc.idx].lctx.clone();
    let except = lctx_codes(chk, &cc.fvars);
    if crate::MCtx::lctx_sub_prefix(&d.lctx, &target, &except) {
        return Ok(Ok(m));
    }
    if chk.ctx.mctx().read_only(&d) || d.kind == crate::MVarKind::SyntheticOpaque {
        return Ok(Err(CheckFail::Failure));
    }
    if !chk.ctx.config().ctx_approx || !crate::MCtx::lctx_sub_prefix(&target, &d.lctx, &[]) {
        return Ok(Err(CheckFail::Failure));
    }
    // An auxiliary metavariable with a smaller context: `m`'s context without the variables
    // outside `?mvar`'s and the abstracted ones that depend on those.
    let mut erased: Vec<u32> = Vec::new();
    for &k in d.lctx.iter() {
        if target.contains(&k) {
            continue;
        }
        let x = of_lctx_code(chk, k);
        if cc.fvars.contains(&x) {
            if local_decl_depends_on(chk, &d.lctx, x, &erased) {
                erased.push(k);
            }
        } else {
            erased.push(k);
        }
    }
    let lctx = d.lctx.without(&erased);
    let ty = match check(chk, cc, d.ty)? {
        Ok(t) => t,
        Err(f) => return Ok(Err(f)),
    };
    let n = chk
        .ctx
        .mctx_mut()
        .mk_fresh_aux_mvar(&mut chk.st, ty, lctx, d.num_scope_args);
    chk.ctx.mctx_mut().assign(m, n);
    Ok(Ok(n))
}

/// `CheckAssignment.checkApp e`
fn check_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, cc: &mut CheckCtx, e: ExprId) -> R<CR> {
    let (f, args) = crate::app_spine_small(&chk.st, e);
    let fvar_args = args
        .iter()
        .all(|&a| matches!(chk.st.expr_view(a), ExprView::FVar(_)));
    if matches!(chk.st.expr_view(f), ExprView::MVar(_)) && chk.ctx.config().ctx_approx && fvar_args
    {
        let f2 = match check(chk, cc, f)? {
            Ok(r) => r,
            Err(x) => return Ok(Err(x)),
        };
        let mut args2 = Vec::with_capacity(args.len());
        let mut out_of_scope = false;
        for &a in &args {
            match check(chk, cc, a)? {
                Ok(r) => args2.push(r),
                Err(CheckFail::OutOfScope) => {
                    out_of_scope = true;
                    break;
                }
                Err(x) => return Ok(Err(x)),
            }
        }
        if !out_of_scope {
            return Ok(Ok(chk.st.mk_apps(f2, &args2)));
        }
        if !matches!(chk.st.expr_view(f2), ExprView::MVar(_)) {
            return Ok(Err(CheckFail::OutOfScope));
        }
        crate::ensure_mvar(chk, f2);
        if chk.ctx.mctx().is_delayed_assigned(f2) {
            return Ok(Err(CheckFail::OutOfScope));
        }
        // `?f := fun _ … _ => ?n`, `?n` a fresh metavariable in `?mvar`'s context.
        let e_ty = crate::infer::infer_type(chk, e)?;
        let ty = match check(chk, cc, e_ty)? {
            Ok(t) => t,
            Err(x) => return Ok(Err(x)),
        };
        let lctx = chk.ctx.mctx().decls()[cc.idx].lctx.clone();
        let n = chk
            .ctx
            .mctx_mut()
            .mk_fresh_aux_mvar(&mut chk.st, ty, lctx, 0);
        if assign_to_const_fun(chk, f2, args.len(), n)? {
            return Ok(Ok(n));
        }
        return Ok(Err(CheckFail::OutOfScope));
    }
    let f2 = match check(chk, cc, f)? {
        Ok(r) => r,
        Err(x) => return Ok(Err(x)),
    };
    let mut args2 = Vec::with_capacity(args.len());
    for &a in &args {
        match check(chk, cc, a)? {
            Ok(r) => args2.push(r),
            Err(x) => return Ok(Err(x)),
        }
    }
    Ok(Ok(chk.st.mk_apps(f2, &args2)))
}

/// `CheckAssignment.assignToConstFun mvar numArgs newMVar`: `mvar := fun xs => newMVar`.
fn assign_to_const_fun<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    n: usize,
    new_mvar: ExprId,
) -> R<bool> {
    if chk.ctx.mctx().decl_index(mvar).is_none() {
        C::decode_mvar(chk, mvar);
    }
    let Some(idx) = chk.ctx.mctx().decl_index(mvar) else {
        return decline("assignToConstFun: a metavariable the question did not decode");
    };
    let ty = chk.ctx.mctx().decls()[idx].ty;
    forall_bounded_telescope(chk, ty, n, |chk, xs, _| {
        if xs.len() != n {
            return Ok(false);
        }
        let v = mk_lambda_fvars_with_let_deps(chk, xs, new_mvar)?;
        let Some(v) = check_assignment_aux(chk, idx, mvar, &[], false, v)? else {
            return Ok(false);
        };
        check_types_and_assign(chk, mvar, v)
    })
}

/// `mkLambdaFVarsWithLetDeps xs v`: `fun xs => v`, eta-reduced at each binder (`etaReduce :=
/// true`, `usedLetOnly := true`), binder types head-beta reduced, including any transitive
/// dependent `let` declarations between `xs[0]` and `xs[last]`.
fn mk_lambda_fvars_with_let_deps<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    v: ExprId,
) -> R<ExprId> {
    if xs.is_empty() {
        return Ok(v);
    }
    let owned: Vec<ExprId>;
    let ys: &[ExprId] = if xs.len() > 1 && C::let_decls_between(chk, xs[0], xs[xs.len() - 1]) {
        let Some(slice) = C::lctx_slice_between(chk, xs[0], xs[xs.len() - 1]) else {
            return decline("mkLambdaFVarsWithLetDeps: let declarations between the variables");
        };
        let mut s: FxHashSet<ExprId> = xs.iter().copied().collect();
        // `collectLetDepsAux`: walk backwards from `stop` down to `start + 1`.
        let pos_of: FxHashMap<ExprId, usize> =
            slice.iter().enumerate().map(|(i, &e)| (e, i)).collect();
        for &cur in slice.iter().skip(1).rev() {
            if !s.contains(&cur) {
                continue;
            }
            let Some(d) = chk.local_decl(cur) else {
                continue;
            };
            let mut walk = |root: ExprId| {
                let root = inst(chk, root);
                let mut seen = FxHashSet::default();
                let mut st = vec![root];
                while let Some(e) = st.pop() {
                    if !chk.st.expr(e).has_fvar() || !seen.insert(e) {
                        continue;
                    }
                    match chk.st.expr_view(e) {
                        ExprView::FVar(_) => {
                            if let Some(&p) = pos_of.get(&e)
                                && p > 0
                                && chk.is_let_fvar(e)
                            {
                                s.insert(e);
                            }
                        }
                        ExprView::App(f, a) => {
                            st.push(a);
                            st.push(f);
                        }
                        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                            st.push(b);
                            st.push(t);
                        }
                        ExprView::Let(_, t, val, b, _) => {
                            st.push(b);
                            st.push(val);
                            st.push(t);
                        }
                        ExprView::MData(_, b) | ExprView::Proj(_, _, b) => st.push(b),
                        _ => {}
                    }
                }
            };
            walk(d.ty);
            if let Some(val) = d.value {
                walk(val);
            }
        }
        if s.len() > xs.len() && xs.iter().all(|x| pos_of.contains_key(x)) {
            owned = slice.into_iter().filter(|e| s.contains(e)).collect();
            &owned
        } else {
            xs
        }
    } else {
        xs
    };
    let mut decls = Vec::with_capacity(ys.len());
    for &x in ys {
        let Some(d) = chk.local_decl(x) else {
            return decline("mkLambdaFVars: an unknown free variable");
        };
        decls.push(d);
    }
    // `elimMVarDeps ys v`: instantiate assigned mvars and eliminate any unassigned mvar whose
    // local context overlaps `ys` (MetavarContext.lean's `MkBinding.elimMVar`).
    let v = elim_mvar_deps(chk, ys, v)?;
    let mut e = chk.abstract_fvars(v, ys);
    for i in (0..ys.len()).rev() {
        let d = &decls[i];
        let ty = head_beta(chk, d.ty);
        // `abstractRange ys i type` runs `elimMVarDeps` on the binder type too.
        let ty = elim_mvar_deps(chk, &ys[..i], ty)?;
        let ty = chk.abstract_fvars(ty, &ys[..i]);
        if let Some(val) = d.value {
            // `usedLetOnly := true` (dependent `let` only; `have` / `nondep` abstracts as `lam`):
            if !has_loose_bvar(chk, e, 0) {
                e = lower_loose_bvars(chk, e);
                continue;
            }
            let val = head_beta(chk, val);
            let val = elim_mvar_deps(chk, &ys[..i], val)?;
            let val = chk.abstract_fvars(val, &ys[..i]);
            e = chk.st.mk_let(d.name, ty, val, e, false);
            continue;
        }
        // `mkLambda'`: `fun x => f x` with `x` not in `f` is `f`.
        if let ExprView::App(f, a) = chk.st.expr_view(e)
            && matches!(chk.st.expr_view(a), ExprView::BVar(0))
            && !has_loose_bvar(chk, f, 0)
        {
            e = lower_loose_bvars(chk, f);
            continue;
        }
        e = chk.st.mk_lam(d.name, ty, e, d.bi);
    }
    Ok(e)
}

/// `MetavarContext.elimMVarDeps xs e` (Lean/MetavarContext.lean): replaces any unassigned
/// metavariable `?m` in `e` whose local context overlaps `xs` by `?m_new toRevert`, assigning
/// `?m := ?m_new toRevert` where `?m_new` lives in `?m`'s local context minus `toRevert`.
pub(crate) fn elim_mvar_deps<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
) -> R<ExprId> {
    let e = crate::elim_inst(chk, e);
    if xs.is_empty() || !chk.st.expr(e).has_expr_mvar() {
        return Ok(e);
    }
    let foreign = lctx_codes(chk, xs);
    if foreign.is_empty() {
        return Ok(e);
    }
    let mut changed = false;
    let mut subst_opaque: FxHashMap<ExprId, ExprId> = FxHashMap::default();
    for m in mvars_of(chk, e) {
        crate::ensure_mvar(chk, m);
        if chk.ctx.mctx().value(m).is_some() {
            continue;
        }
        if chk.ctx.mctx().decl(m).is_none() {
            C::decode_mvar(chk, m);
        }
        let Some(d) = chk.ctx.mctx().decl(m).cloned() else {
            continue;
        };
        if !d.lctx.iter().any(|k| foreign.contains(k)) {
            continue;
        }
        let is_opaque_or_delayed =
            d.kind == crate::MVarKind::SyntheticOpaque || chk.ctx.mctx().is_delayed_assigned(m);
        // `getInScope` + `collectForwardDeps` over `d.lctx`.
        let mut to_revert: Vec<u32> = Vec::new();
        for &k in d.lctx.iter() {
            if foreign.contains(&k) {
                to_revert.push(k);
            } else if !to_revert.is_empty() {
                let x = of_lctx_code(chk, k);
                if local_decl_depends_on(chk, &d.lctx, x, &to_revert) {
                    to_revert.push(k);
                }
            }
        }
        if to_revert.is_empty() {
            continue;
        }
        let revert_fvars: Vec<ExprId> = to_revert.iter().map(|&k| of_lctx_code(chk, k)).collect();
        let mut revert_decls = Vec::with_capacity(revert_fvars.len());
        for &x in &revert_fvars {
            let Some(ld) = C::local_decl_in(chk, &d.lctx, x) else {
                return decline("mkLambdaFVars: elimMVarDeps unknown local decl");
            };
            revert_decls.push(ld);
        }
        let new_lctx = d.lctx.without(&to_revert);
        let new_kind = if is_opaque_or_delayed || !crate::is_assignable(chk, m) {
            crate::MVarKind::SyntheticOpaque
        } else {
            d.kind
        };
        // `mkAuxMVarType` (`usedLetOnly := true`, `MetavarContext.lean:1150-1243`).
        let body = elim_mvar_deps(chk, &revert_fvars, d.ty)?;
        let mut new_ty = chk.abstract_fvars(body, &revert_fvars);
        let mut app_args: Vec<ExprId> = Vec::new();
        for i in (0..revert_fvars.len()).rev() {
            let ld = &revert_decls[i];
            match ld.value {
                Some(val) => {
                    if has_loose_bvar(chk, new_ty, 0) {
                        let ty = head_beta(chk, ld.ty);
                        let ty = elim_mvar_deps(chk, &revert_fvars[..i], ty)?;
                        let ty = chk.abstract_fvars(ty, &revert_fvars[..i]);
                        let val = elim_mvar_deps(chk, &revert_fvars[..i], val)?;
                        let val = chk.abstract_fvars(val, &revert_fvars[..i]);
                        let e2 = chk.st.mk_let(ld.name, ty, val, new_ty, false);
                        new_ty = if new_kind == crate::MVarKind::SyntheticOpaque {
                            let e3 = lift_loose_bvars_by1(chk, e2, 0);
                            chk.st
                                .mk_pi(ld.name, ty, e3, slean_term::BinderInfo::Default)
                        } else {
                            e2
                        };
                    } else if new_kind == crate::MVarKind::SyntheticOpaque {
                        let ty = head_beta(chk, ld.ty);
                        let ty = elim_mvar_deps(chk, &revert_fvars[..i], ty)?;
                        let ty = chk.abstract_fvars(ty, &revert_fvars[..i]);
                        new_ty = chk
                            .st
                            .mk_pi(ld.name, ty, new_ty, slean_term::BinderInfo::Default);
                    } else {
                        new_ty = lower_loose_bvars(chk, new_ty);
                    }
                }
                None => {
                    let ty = head_beta(chk, ld.ty);
                    let ty = elim_mvar_deps(chk, &revert_fvars[..i], ty)?;
                    let ty = chk.abstract_fvars(ty, &revert_fvars[..i]);
                    new_ty = chk.st.mk_pi(ld.name, ty, new_ty, ld.bi);
                }
            }
        }
        for (i, &x) in revert_fvars.iter().enumerate() {
            if new_kind == crate::MVarKind::SyntheticOpaque || revert_decls[i].value.is_none() {
                app_args.push(x);
            }
        }
        let num_scope_args = d.num_scope_args + app_args.len() as u32;
        let new_mvar = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
            &mut chk.st,
            new_ty,
            new_kind,
            new_lctx,
            num_scope_args,
        );
        let result = chk.st.mk_apps(new_mvar, &app_args);
        if is_opaque_or_delayed {
            let (pending, nested) = match chk.ctx.mctx().delayed(m) {
                Some(da) => (da.pending, da.fvars.clone()),
                None => (m, Vec::new()),
            };
            let mut fvars = revert_fvars;
            fvars.extend(nested);
            chk.ctx
                .mctx_mut()
                .add_delayed(new_mvar, crate::DelayedAssign { fvars, pending });
            subst_opaque.insert(m, result);
        } else {
            chk.ctx.mctx_mut().assign(m, result);
        }
        changed = true;
    }
    let out = if changed { crate::elim_inst(chk, e) } else { e };
    if subst_opaque.is_empty() {
        Ok(out)
    } else {
        Ok(subst_expr_mvars(chk, out, &subst_opaque))
    }
}

/// Lifts loose bound variables `>= s` in `e` by `1` (`Expr.liftLooseBVars e s 1`).
fn lift_loose_bvars_by1<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, s: u32) -> ExprId {
    if chk.st.expr(e).loose_bvar_range() <= s {
        return e;
    }
    match chk.st.expr_view(e) {
        ExprView::BVar(i) => chk.st.mk_bvar(if i >= s { i + 1 } else { i }),
        ExprView::App(f, a) => {
            let f2 = lift_loose_bvars_by1(chk, f, s);
            let a2 = lift_loose_bvars_by1(chk, a, s);
            if f2 == f && a2 == a {
                e
            } else {
                chk.st.mk_app(f2, a2)
            }
        }
        ExprView::Lam(n, t, b, bi) => {
            let t2 = lift_loose_bvars_by1(chk, t, s);
            let b2 = lift_loose_bvars_by1(chk, b, s + 1);
            if t2 == t && b2 == b {
                e
            } else {
                chk.st.mk_lam(n, t2, b2, bi)
            }
        }
        ExprView::Pi(n, t, b, bi) => {
            let t2 = lift_loose_bvars_by1(chk, t, s);
            let b2 = lift_loose_bvars_by1(chk, b, s + 1);
            if t2 == t && b2 == b {
                e
            } else {
                chk.st.mk_pi(n, t2, b2, bi)
            }
        }
        ExprView::Let(n, t, v, b, nd) => {
            let t2 = lift_loose_bvars_by1(chk, t, s);
            let v2 = lift_loose_bvars_by1(chk, v, s);
            let b2 = lift_loose_bvars_by1(chk, b, s + 1);
            if t2 == t && v2 == v && b2 == b {
                e
            } else {
                chk.st.mk_let(n, t2, v2, b2, nd)
            }
        }
        ExprView::MData(m, b) => {
            let b2 = lift_loose_bvars_by1(chk, b, s);
            if b2 == b { e } else { chk.st.mk_mdata(m, b2) }
        }
        ExprView::Proj(n, i, b) => {
            let b2 = lift_loose_bvars_by1(chk, b, s);
            if b2 == b { e } else { chk.st.mk_proj(n, i, b2) }
        }
        _ => e,
    }
}

/// Replaces each metavariable key in `map` occurring inside `e` by its mapped term.
fn subst_expr_mvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    map: &FxHashMap<ExprId, ExprId>,
) -> ExprId {
    if !chk.st.expr(e).has_expr_mvar() {
        return e;
    }
    if let Some(&r) = map.get(&e) {
        return r;
    }
    match chk.st.expr_view(e) {
        ExprView::App(f, a) => {
            let f2 = subst_expr_mvars(chk, f, map);
            let a2 = subst_expr_mvars(chk, a, map);
            if f2 == f && a2 == a {
                e
            } else {
                chk.st.mk_app(f2, a2)
            }
        }
        ExprView::Lam(n, t, b, bi) => {
            let t2 = subst_expr_mvars(chk, t, map);
            let b2 = subst_expr_mvars(chk, b, map);
            if t2 == t && b2 == b {
                e
            } else {
                chk.st.mk_lam(n, t2, b2, bi)
            }
        }
        ExprView::Pi(n, t, b, bi) => {
            let t2 = subst_expr_mvars(chk, t, map);
            let b2 = subst_expr_mvars(chk, b, map);
            if t2 == t && b2 == b {
                e
            } else {
                chk.st.mk_pi(n, t2, b2, bi)
            }
        }
        ExprView::Let(n, t, v, b, nd) => {
            let t2 = subst_expr_mvars(chk, t, map);
            let v2 = subst_expr_mvars(chk, v, map);
            let b2 = subst_expr_mvars(chk, b, map);
            if t2 == t && v2 == v && b2 == b {
                e
            } else {
                chk.st.mk_let(n, t2, v2, b2, nd)
            }
        }
        ExprView::MData(m, b) => {
            let b2 = subst_expr_mvars(chk, b, map);
            if b2 == b { e } else { chk.st.mk_mdata(m, b2) }
        }
        ExprView::Proj(n, i, b) => {
            let b2 = subst_expr_mvars(chk, b, map);
            if b2 == b { e } else { chk.st.mk_proj(n, i, b2) }
        }
        _ => e,
    }
}

/// `e.headBeta`
pub fn head_beta<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    if chk.st.expr(e).kind() != slean_term::ExprKind::App
        || !is_head_beta_target_fn(chk, chk.st.app_head(e))
    {
        return e;
    }
    let (f, args) = crate::app_spine_small(&chk.st, e);
    beta_rev(chk, f, &args, false)
}

/// `isHeadBetaTargetFn false f`
pub(crate) fn is_head_beta_target_fn<C: ArenaCtx>(chk: &Checker<'_, C>, f: ExprId) -> bool {
    match chk.st.expr_view(f) {
        ExprView::Lam(..) => true,
        ExprView::MData(_, b) => is_head_beta_target_fn(chk, b),
        _ => false,
    }
}

/// Whether the loose bound variable `#i` occurs in `e`.
pub(crate) fn has_loose_bvar<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, i: u32) -> bool {
    if chk.st.expr(e).loose_bvar_range() <= i {
        return false;
    }
    match chk.st.expr_view(e) {
        ExprView::BVar(j) => j == i,
        ExprView::App(f, a) => has_loose_bvar(chk, f, i) || has_loose_bvar(chk, a, i),
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
            has_loose_bvar(chk, t, i) || has_loose_bvar(chk, b, i + 1)
        }
        ExprView::Let(_, t, v, b, _) => {
            has_loose_bvar(chk, t, i) || has_loose_bvar(chk, v, i) || has_loose_bvar(chk, b, i + 1)
        }
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => has_loose_bvar(chk, x, i),
        _ => false,
    }
}

/// `e.lowerLooseBVars 1 1`: every loose bound variable `#j` (`j ≥ 1`) becomes `#(j-1)`.
pub(crate) fn lower_loose_bvars<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    slean_kernel::lower_loose_bvars(&mut chk.st, e, 1, 1)
}

/// `checkTypesAndAssign mvar v`
fn check_types_and_assign<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    v: ExprId,
) -> R<bool> {
    if !C::defeq_tracing(chk) {
        return check_types_and_assign_inner(chk, mvar, v);
    }
    let mty = chk
        .ctx
        .mctx()
        .decl(mvar)
        .map(|d| d.ty)
        .unwrap_or_else(|| chk.st.mk_sort(slean_term::LevelId::ZERO));
    let vty = crate::infer::infer_type(chk, v)
        .unwrap_or_else(|_| chk.st.mk_sort(slean_term::LevelId::ZERO));
    let mvar_ty = crate::inst_shown(chk, mty);
    let val = crate::inst_shown(chk, v);
    let val_ty = crate::inst_shown(chk, vty);
    C::defeq_trace_push(
        chk,
        crate::trace::DefEqTraceEvent::CheckTypesEnter {
            mvar,
            mvar_ty,
            val,
            val_ty,
        },
    );
    let r = check_types_and_assign_inner(chk, mvar, v);
    let outcome = match &r {
        Ok(true) => crate::synth::SynthTraceOutcome::Ok,
        Ok(false) => crate::synth::SynthTraceOutcome::Fail,
        Err(e) if crate::is_stuck(e) => crate::synth::SynthTraceOutcome::Stuck,
        Err(_) => crate::synth::SynthTraceOutcome::Fail,
    };
    C::defeq_trace_push(
        chk,
        crate::trace::DefEqTraceEvent::CheckTypesExit { outcome },
    );
    r
}

fn check_types_and_assign_inner<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    v: ExprId,
) -> R<bool> {
    if crate::tracing() {
        let (a, b) = (chk.pp(mvar), chk.pp(v));
        crate::trace(|| format!("  assign? {a} := {b}"));
    }
    crate::ensure_mvar(chk, mvar);
    let Some(d) = chk.ctx.mctx().decl(mvar).cloned() else {
        return Ok(false);
    };
    let flags = chk.ctx.flags();
    if d.instance_typed && flags.respect_transparency_instance_search_types {
        let v = inst(chk, v);
        if spine_mvars_admissible(chk, v)? {
            // `inferType mvar`: the declared type, as it is.
            let mty = d.ty;
            let vty = crate::infer::infer_type(chk, v)?;
            if check_types_for_instance_typed(chk, mty, vty, v)? {
                chk.ctx.mctx_mut().assign(mvar, v);
                return Ok(true);
            }
        }
        // `synthInstanceTypedMVarAndUnify mvar v`: the instance synthesized now, the candidate
        // then required to be definitionally equal to it.
        return crate::defeq::check_point(chk, |chk| {
            if !C::synth_pending(chk, mvar)? {
                return Ok(false);
            }
            let synthesized = inst(chk, mvar);
            crate::defeq::is_expr_def_eq_aux(chk, v, synthesized)
        });
    }
    let mty = d.ty;
    let vty = crate::infer::infer_type(chk, v)?;
    let ok = if flags.respect_transparency_types && flags.respect_transparency {
        let cfg = implicit_config_traced(chk);
        C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, mty, vty))?
    } else {
        let cfg = infer_type_config(chk.ctx.config());
        C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, mty, vty))?
    };
    if ok {
        chk.ctx.mctx_mut().assign(mvar, v);
    }
    Ok(ok)
}

/// `spineMVarsAdmissible e`
fn spine_mvars_admissible<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    if !chk.st.expr(e).has_expr_mvar() {
        return Ok(true);
    }
    match chk.st.expr_view(e) {
        ExprView::MVar(_) => {
            crate::ensure_mvar(chk, e);
            if let Some(da) = chk.ctx.mctx().delayed(e).cloned() {
                return spine_mvars_admissible(chk, da.pending);
            }
            if chk.ctx.mctx().decl(e).is_none() {
                C::decode_mvar(chk, e);
            }
            match chk.ctx.mctx().decl(e) {
                Some(d) => Ok(d.instance_typed || !crate::is_assignable(chk, e)),
                None => decline("spineMVarsAdmissible: an unknown metavariable"),
            }
        }
        ExprView::App(f, _) => spine_mvars_admissible(chk, f),
        ExprView::Lam(_, _, b, _) => spine_mvars_admissible(chk, b),
        ExprView::Let(_, _, v, b, _) => {
            Ok(spine_mvars_admissible(chk, v)? && spine_mvars_admissible(chk, b)?)
        }
        ExprView::Proj(_, _, s) | ExprView::MData(_, s) => spine_mvars_admissible(chk, s),
        _ => Ok(true),
    }
}

/// `checkTypesForInstanceTypedMVarAssignment mvarType vType v`
fn check_types_for_instance_typed<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mty: ExprId,
    vty: ExprId,
    v: ExprId,
) -> R<bool> {
    let cfg = instances_config(chk.ctx.config());
    if C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, mty, vty))? {
        return Ok(true);
    }
    if !matches!(chk.st.expr_view(mty), ExprView::Pi(..)) {
        return Ok(false);
    }
    let flags = chk.ctx.flags();
    let higher = if flags.respect_transparency_types && flags.respect_transparency {
        implicit_config_traced(chk)
    } else {
        infer_type_config(chk.ctx.config())
    };
    if !C::with_config(chk, higher, |chk| is_expr_def_eq_aux(chk, mty, vty))? {
        return Ok(false);
    }
    // `forallTelescope mvarType`: a fresh free variable (a name of the generator) per binder, then
    // the class-typed binders' `isClass?` (`withNewLocalInstancesImp`).
    let mut ty = mty;
    let mut xs = Vec::new();
    while let ExprView::Pi(n, dom, body, bi) = chk.st.expr_view(ty) {
        let x = crate::fresh_local(chk, n, dom, bi, None);
        xs.push(x);
        ty = chk.instantiate_body(body, x);
    }
    scoped(chk, |chk| {
        open_binders(chk, &xs)?;
        let app = chk.st.mk_apps(v, &xs);
        let app_ty = crate::infer::infer_type(chk, app)?;
        let cfg = instances_config(chk.ctx.config());
        C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, ty, app_ty))
    })
}

/// `processAssignmentFOApproxAux mvar args v`
fn fo_approx_aux<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    args: &[ExprId],
    v: ExprId,
) -> R<bool> {
    match chk.st.expr_view(v) {
        ExprView::MData(_, e) => fo_approx_aux(chk, mvar, args, e),
        ExprView::App(f, a) => {
            let Some((&last, init)) = args.split_last() else {
                return Ok(false);
            };
            if !is_expr_def_eq_aux(chk, last, a)? {
                return Ok(false);
            }
            let lhs = chk.st.mk_apps(mvar, init);
            is_expr_def_eq_aux(chk, lhs, f)
        }
        _ => Ok(false),
    }
}

/// `processAssignmentFOApprox mvar args v`
fn fo_approx<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    args: &[ExprId],
    v: ExprId,
) -> R<bool> {
    let mut v = v;
    loop {
        if !chk.ctx.config().fo_approx {
            return Ok(false);
        }
        v = head_beta(chk, v);
        if C::defeq_tracing(chk) {
            C::defeq_trace_push(
                chk,
                crate::trace::DefEqTraceEvent::FoApprox {
                    mvar,
                    args: args.to_vec(),
                    val: v,
                },
            );
        }
        if check_point(chk, |chk| fo_approx_aux(chk, mvar, args, v))? {
            return Ok(true);
        }
        match crate::defeq::unfold_definition(chk, v)? {
            Some(w) => v = w,
            None => return Ok(false),
        }
    }
}

/// `processAssignmentFOApprox mvar args v <||> processConstApprox mvar args i v`
fn use_fo_approx<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    idx: usize,
    mvar: ExprId,
    args: &[ExprId],
    pattern_prefix: usize,
    v: ExprId,
) -> R<bool> {
    if fo_approx(chk, mvar, args, v)? {
        return Ok(true);
    }
    process_const_approx(chk, idx, mvar, args, pattern_prefix, v)
}

/// `forallBoundedTelescope ty n k` (`forallTelescopeReducingAuxAux`, Lean v4.36.0
/// `src/Lean/Meta/Basic.lean`): `k` on the free variables of `ty`'s first `n` binders (fewer when it
/// has fewer, after `whnf`) and the body, in their context. Each binder takes a name
/// (`mkFreshFVarId`), and each run of binders, where the body is reduced (`whnf`) or the bound
/// reached, its class-typed binders' `isClass?` (`withNewLocalInstancesImp`), which take theirs.
pub(crate) fn forall_bounded_telescope<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    n: usize,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], ExprId) -> R<T>,
) -> R<T> {
    scoped(chk, |chk| {
        let mut xs = Vec::new();
        // `t` with its loose bound variables those of `xs[j..]`: each binder's type is instantiated
        // with them (`instantiateRevRange`), the body only where it is reduced or returned.
        let mut t = ty;
        let mut j = 0;
        loop {
            if xs.len() < n
                && let ExprView::Pi(name, d, b, bi) = chk.st.expr_view(t)
            {
                let d = chk.instantiate_rev(d, &xs[j..]);
                let x = crate::fresh_local(chk, name, d, bi, None);
                xs.push(x);
                t = b;
                continue;
            }
            t = chk.instantiate_rev(t, &xs[j..]);
            open_binders(chk, &xs[j..])?;
            if xs.len() < n {
                let w = chk.whnf(t)?;
                if matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
                    j = xs.len();
                    t = w;
                    continue;
                }
            }
            break;
        }
        k(chk, &xs, t)
    })
}

/// `instantiateForall ty ps`: `ty`'s first binders (after `whnf`) instantiated with `ps`.
fn instantiate_forall<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    ps: &[ExprId],
) -> R<Option<ExprId>> {
    let mut t = ty;
    for &p in ps {
        let w = chk.whnf(t)?;
        let ExprView::Pi(_, _, b, _) = chk.st.expr_view(w) else {
            return Ok(None);
        };
        t = chk.instantiate_body(b, p);
    }
    Ok(Some(t))
}

/// `MVarId.checkedAssign mvar v` (Lean v4.36.0 `src/Lean/Meta/ExprDefEq.lean`,
/// `checkedAssignImpl`): `v`, as `checkAssignment` fixes it, assigned to the unassigned `mvar`
/// when the check succeeds.
pub fn checked_assign<C: ArenaCtx>(chk: &mut Checker<'_, C>, mvar: ExprId, v: ExprId) -> R<bool> {
    crate::ensure_mvar(chk, mvar);
    let Some(idx) = chk.ctx.mctx().decl_index(mvar) else {
        return decline("checkedAssign: a metavariable the question did not decode");
    };
    if chk.ctx.mctx().value(mvar).is_some() {
        return decline("checkedAssign: an assigned metavariable");
    }
    match check_assignment(chk, idx, mvar, &[], v)? {
        Checked::Ok(v) => {
            chk.ctx.mctx_mut().assign(mvar, v);
            Ok(true)
        }
        Checked::Fail => Ok(false),
    }
}

/// `assignConst mvar numArgs v`: `mvar := fun xs => v` for its type's first `numArgs` binders,
/// when the value checks.
fn assign_const<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    idx: usize,
    mvar: ExprId,
    n: usize,
    v: ExprId,
) -> R<bool> {
    let ty = chk.ctx.mctx().decls()[idx].ty;
    forall_bounded_telescope(chk, ty, n, |chk, xs, _| {
        if xs.len() != n {
            return Ok(false);
        }
        let v = mk_lambda_fvars_with_let_deps(chk, xs, v)?;
        match check_assignment(chk, idx, mvar, &[], v)? {
            Checked::Fail => Ok(false),
            Checked::Ok(v) => check_types_and_assign(chk, mvar, v),
        }
    })
}

/// `processConstApprox mvar args patternVarPrefix v`: the longest prefix of the pattern
/// arguments that makes a valid assignment of the constant function, else `assignConst`.
fn process_const_approx<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    idx: usize,
    mvar: ExprId,
    args: &[ExprId],
    pattern_prefix: usize,
    v: ExprId,
) -> R<bool> {
    let d = &chk.ctx.mctx().decls()[idx];
    let (ty, num_scope_args) = (d.ty, d.num_scope_args as usize);
    if num_scope_args != args.len() && !chk.ctx.config().const_approx {
        return Ok(false);
    }
    if C::defeq_tracing(chk) {
        C::defeq_trace_push(
            chk,
            crate::trace::DefEqTraceEvent::ConstApprox {
                mvar,
                args: args.to_vec(),
                val: v,
            },
        );
    }
    if pattern_prefix == 0 {
        return assign_const(chk, idx, mvar, args.len(), v);
    }
    let mut prefix: Vec<ExprId> = args[..pattern_prefix].to_vec();
    let Some(ty2) = instantiate_forall(chk, ty, &prefix)? else {
        return decline("processConstApprox: instantiateForall: too many parameters");
    };
    let suffix = args.len() - prefix.len();
    forall_bounded_telescope(chk, ty2, suffix, |chk, xs, _| {
        if xs.len() != suffix {
            return assign_const(chk, idx, mvar, args.len(), v);
        }
        // `go`: on a failure (`cont`), the last argument of the prefix moves into the value.
        let mut w = mk_lambda_fvars_with_let_deps(chk, xs, v)?;
        loop {
            if let Checked::Ok(w_new) = check_assignment(chk, idx, mvar, &prefix, w)? {
                let w_new = mk_lambda_fvars_with_let_deps(chk, &prefix, w_new)?;
                let ok = if prefix.iter().any(|&a| in_mvar_lctx(chk, idx, a)) {
                    crate::check::is_type_correct(chk, w_new)?
                } else {
                    true
                };
                if ok && check_types_and_assign(chk, mvar, w_new)? {
                    return Ok(true);
                }
            }
            let Some(last) = prefix.pop() else {
                return assign_const(chk, idx, mvar, args.len(), v);
            };
            w = mk_lambda_fvars_with_let_deps(chk, &[last], w)?;
        }
    })
}

/// `processAssignment mvarApp v`: `mvarApp`'s head an unassigned metavariable.
pub(crate) fn process_assignment<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar_app: ExprId,
    v: ExprId,
) -> R<bool> {
    let tracing = C::defeq_tracing(chk);
    if tracing {
        C::defeq_trace_push(
            chk,
            crate::trace::DefEqTraceEvent::AssignEnter {
                lhs: mvar_app,
                rhs: v,
            },
        );
    }
    let res = process_assignment_inner(chk, mvar_app, v);
    if tracing {
        let outcome = match &res {
            Ok(true) => crate::synth::SynthTraceOutcome::Ok,
            Ok(false) => crate::synth::SynthTraceOutcome::Fail,
            Err(_) => crate::synth::SynthTraceOutcome::Stuck,
        };
        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::AssignExit { outcome });
    }
    res
}

fn process_assignment_inner<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar_app: ExprId,
    v: ExprId,
) -> R<bool> {
    let (mvar, mut args) = crate::app_spine_small(&chk.st, mvar_app);
    if chk.ctx.mctx().decl_index(mvar).is_none() {
        C::decode_mvar(chk, mvar);
    }
    let Some(idx) = chk.ctx.mctx().decl_index(mvar) else {
        return decline("processAssignment: a metavariable the question did not decode");
    };
    let quasi = chk.ctx.config().quasi_pattern_approx;
    let mut use_quasi = false;
    let mut i = 0;
    while i < args.len() {
        let arg = simp_assignment_arg(chk, args[i])?;
        args[i] = arg;
        match chk.st.expr_view(arg) {
            ExprView::FVar(_) => {
                if args[..i].contains(&arg) {
                    return use_fo_approx(chk, idx, mvar, &args, i, v);
                }
                if in_mvar_lctx(chk, idx, arg) {
                    if !quasi {
                        return use_fo_approx(chk, idx, mvar, &args, i, v);
                    }
                    use_quasi = true;
                }
                i += 1;
            }
            _ => return use_fo_approx(chk, idx, mvar, &args, i, v),
        }
    }
    // `useFOApprox` takes the value as given; the rest its instantiation (A4).
    let v0 = v;
    let v = inst(chk, v);
    if chk.st.app_head(v) == mvar {
        return use_fo_approx(chk, idx, mvar, &args, args.len(), v0);
    }
    match check_assignment(chk, idx, mvar, &args, v)? {
        Checked::Fail => use_fo_approx(chk, idx, mvar, &args, args.len(), v0),
        Checked::Ok(v) => {
            if C::defeq_tracing(chk) {
                C::defeq_trace_push(
                    chk,
                    crate::trace::DefEqTraceEvent::BeforeMkLambda {
                        mvar,
                        args: args.to_vec(),
                        val: v,
                    },
                );
            }
            let v = mk_lambda_fvars_with_let_deps(chk, &args, v)?;
            if use_quasi && !crate::check::is_type_correct(chk, v)? {
                if C::defeq_tracing(chk) {
                    C::defeq_trace_push(
                        chk,
                        crate::trace::DefEqTraceEvent::AssignTypeError { mvar, val: v },
                    );
                }
                return use_fo_approx(chk, idx, mvar, &args, args.len(), v0);
            }
            check_types_and_assign(chk, mvar, v)
        }
    }
}

/// `processAssignment' mvarApp v`: on failure, `v`'s `whnf` is tried.
pub(crate) fn process_assignment_prime<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar_app: ExprId,
    v: ExprId,
) -> R<bool> {
    if process_assignment(chk, mvar_app, v)? {
        return Ok(true);
    }
    let w = chk.whnf(v)?;
    if w != v {
        if mvar_app == w {
            return Ok(true);
        }
        return process_assignment(chk, mvar_app, w);
    }
    Ok(false)
}

/// `isDefEqMVarSelf mvar args₁ args₂`
pub(crate) fn is_def_eq_mvar_self<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    a1: &[ExprId],
    a2: &[ExprId],
) -> R<bool> {
    if a1.len() != a2.len() {
        return Ok(false);
    }
    if is_def_eq_args(chk, mvar, a1, a2)? {
        return Ok(true);
    }
    crate::ensure_mvar(chk, mvar);
    let Some(idx) = chk.ctx.mctx().decl_index(mvar) else {
        return Ok(false);
    };
    let d = chk.ctx.mctx().decls()[idx].clone();
    if !crate::is_assignable(chk, mvar) || chk.ctx.mctx().value(mvar).is_some() {
        return Ok(false);
    }
    if d.num_scope_args as usize == a1.len() || chk.ctx.config().const_approx {
        // `?m := fun xs => ?n`, `?n` an auxiliary metavariable of `?m xs`'s type.
        let app = chk.st.mk_apps(mvar, a1);
        let ty = crate::infer::infer_type(chk, app)?;
        let n = chk
            .ctx
            .mctx_mut()
            .mk_fresh_aux_mvar(&mut chk.st, ty, d.lctx.clone(), 0);
        return assign_const(chk, idx, mvar, a1.len(), n);
    }
    Ok(false)
}

/// `isDefEqQuickMVarMVar t s`: both `?m …` with assignable heads.
pub(crate) fn is_def_eq_quick_mvar_mvar<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
    s: ExprId,
) -> R<LB> {
    let is_mvar =
        |chk: &Checker<'_, C>, e: ExprId| matches!(chk.st.expr_view(e), ExprView::MVar(_));
    if is_mvar(chk, s) && !is_mvar(chk, t) {
        if check_point(chk, |chk| process_assignment(chk, s, t))? {
            return Ok(LB::True);
        }
        return Ok(LB::of(process_assignment(chk, t, s)?));
    }
    if check_point(chk, |chk| process_assignment(chk, t, s))? {
        return Ok(LB::True);
    }
    Ok(LB::of(process_assignment(chk, s, t)?))
}
