//! Metavariable assignment of Meta's unifier (Lean v4.36.0's `src/Lean/Meta/ExprDefEq.lean`:
//! `processAssignment`, `processAssignment'`, `processAssignmentFOApprox`, `checkAssignment` and
//! `CheckAssignmentQuick`, `typeOccursCheck`, `mkLambdaFVarsWithLetDeps`, `checkTypesAndAssign`,
//! `isDefEqMVarSelf`; Copyright (c) 2019 Microsoft Corporation, Apache 2.0) over the native
//! metavariable context. What would make an auxiliary metavariable (constant approximation,
//! `elimMVarDeps`, context approximation) or synthesize an instance declines.

use crate::Checker;
use crate::R;
use crate::ctx::FOREIGN_FVAR;
use crate::defeq::{
    LB, check_point, implicit_config_traced, infer_type_config, instances_config, is_def_eq_args,
    is_expr_def_eq_aux,
};
use crate::synth::{open_binders, scoped};
use crate::trace::{self, Class, Piece};
use crate::{ArenaCtx, beta_rev, decline, inst};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_kernel::walk::Walk;
use slean_term::{ExprId, ExprView, FVarId, Natural, Shape, Terms as _, TermsMut as _};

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
    let mut walk: Walk = Walk::new(e);
    let (mut visited, mut occurs) = (0, false);
    while !occurs && let Some(y) = walk.next(&chk.st, |_, n| n.has_expr_mvar()) {
        visited += 1;
        if !matches!(chk.st.expr_view(y), ExprView::MVar(_)) {
            continue;
        }
        let mut m = y;
        loop {
            occurs = m == mvar;
            if occurs {
                break;
            }
            crate::ensure_mvar(chk, m);
            let mctx = chk.ctx.mctx();
            if let Some(v) = mctx.value(m) {
                walk.also(v);
                break;
            }
            match mctx.delayed(m) {
                Some(d) => m = d.pending,
                None => break,
            }
        }
    }
    charge_visited(chk, visited);
    !occurs
}

/// The unassigned metavariables of `e` (instantiated).
fn mvars_of<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut walk: Walk = Walk::new(e);
    // (`typeOccursCheck`'s, which says of each term whether it's new.)
    let mut beats = 0;
    while let Some(y) = walk.next(&chk.st, |_, n| n.has_expr_mvar()) {
        let y_view = chk.st.expr_view(y);
        beats += 1 + crate::beats::met(y_view);
        if matches!(y_view, ExprView::MVar(_)) {
            out.push(y);
        }
    }
    chk.ctx.called(beats);
    out
}

/// The value of a metavariable.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Value {
    pub(crate) e: ExprId,
    /// `CheckAssignment.check` made it, which `checkAssignment` runs where its quick look at the value isn't enough: each
    /// application in it that has a variable or a metavariable is a new object of Lean's, and equal ones are one. A value that
    /// passes the quick look stays the object that it is, with its copies of equal terms.
    pub(crate) made_anew: bool,
}

impl Value {
    pub(crate) fn as_it_is(e: ExprId) -> Value {
        Value {
            e,
            made_anew: false,
        }
    }

    /// `fun xs => self`, by [`mk_lambda_fvars_with_let_deps`].
    fn under<C: ArenaCtx>(self, chk: &mut Checker<'_, C>, xs: &[ExprId]) -> R<Value> {
        let e = mk_lambda_fvars_with_let_deps(chk, xs, self.e)?;
        Ok(Value { e, ..self })
    }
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
    /// The term that's checked, for a trace.
    rhs: ExprId,
    /// By the terms' keys ([`crate::structural_key_of`]).
    cache: FxHashMap<ExprId, ExprId>,
    /// What Lean's takes, but for the terms' values and types that it asks for.
    beats: crate::beats::Call,
}

impl CheckCtx {
    /// `traceM class (addAssignmentInfo what)`
    fn trace<C: ArenaCtx>(&self, chk: &mut Checker<'_, C>, class: Class, what: Piece) {
        trace::line(chk, class, || {
            [
                what,
                Piece::Text(" @ "),
                Piece::Term(self.mvar),
                Piece::Text(" "),
                Piece::list(&self.fvars),
                Piece::Text(" := "),
                Piece::Term(self.rhs),
            ]
        });
    }

    /// The same where `?mvar` would occur in its own value.
    fn trace_occurs<C: ArenaCtx>(&self, chk: &mut Checker<'_, C>) {
        self.trace(chk, Class::OccursCheck, Piece::Text("occurs check failed"));
    }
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
) -> R<Option<Value>> {
    chk.ctx.called(crate::beats::CHECK_ASSIGNMENT);
    for &x in xs {
        let ty = crate::infer::infer_type(chk, x)?;
        if !occurs_check(chk, mvar, ty) {
            return Ok(None);
        }
    }
    if !chk.st.expr(v).has_expr_mvar() && !chk.st.expr(v).has_fvar() {
        return Ok(Some(Value::as_it_is(v)));
    }
    chk.ctx.called(crate::beats::CHECK_ASSIGNMENT_WALK);
    let has_ctx_locals = xs.iter().any(|&x| in_mvar_lctx(chk, idx, x));
    let v = if check_assignment_quick(chk, idx, mvar, xs, has_ctx_locals, v) {
        Value::as_it_is(v)
    } else {
        let vi = inst(chk, v);
        match check_assignment_aux(chk, idx, mvar, xs, has_ctx_locals, vi)? {
            Some(w) => w,
            None => return Ok(None),
        }
    };
    // `typeOccursCheck`: `?m` in the type of none of `v`'s metavariables, each of them declared.
    for m in mvars_of(chk, v.e) {
        crate::ensure_mvar(chk, m);
        let ty = chk.ctx.mctx().decl(m).map(|d| d.ty);
        if !ty.is_some_and(|ty| occurs_check(chk, mvar, ty)) {
            return Ok(None);
        }
    }
    Ok(Some(v))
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
    let mut beats = 0;
    let r = check_assignment_quick_walk(chk, idx, mvar, xs, has_ctx_locals, v, &except, &mut beats);
    chk.ctx.called(beats);
    r
}

/// [`check_assignment_quick`]'s walk, its heartbeats added to `beats`.
#[allow(clippy::too_many_arguments)]
fn check_assignment_quick_walk<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    idx: usize,
    mvar: ExprId,
    xs: &[ExprId],
    has_ctx_locals: bool,
    v: ExprId,
    except: &[u32],
    beats: &mut crate::beats::Call,
) -> bool {
    let mut walk: Walk = Walk::new(v);
    while let Some(y) = walk.next(&chk.st, |_, n| n.has_expr_mvar() || n.has_fvar()) {
        let y_view = chk.st.expr_view(y);
        *beats += crate::beats::met(y_view);
        match y_view {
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
) -> R<Option<Value>> {
    let mut cc = CheckCtx {
        idx,
        mvar,
        fvars: xs.to_vec(),
        has_ctx_locals,
        rhs: v,
        cache: FxHashMap::default(),
        beats: 0,
    };
    let r = check(chk, &mut cc, v);
    chk.ctx.called(cc.beats);
    let made = |e| Value { e, made_anew: true };
    Ok(r?.ok().map(made))
}

/// `CheckAssignment.check e`
fn check<C: ArenaCtx>(chk: &mut Checker<'_, C>, cc: &mut CheckCtx, e: ExprId) -> R<CR> {
    if !chk.st.expr(e).has_expr_mvar() && !chk.st.expr(e).has_fvar() {
        return Ok(Ok(e));
    }
    let key = crate::structural_key_of(chk, e);
    if let Some(&r) = cc.cache.get(&key) {
        cc.beats += crate::beats::MET_AGAIN;
        return Ok(Ok(r));
    }
    let e_view = chk.st.expr_view(e);
    cc.beats += crate::beats::check(e_view, chk.st.app_num_args(e));
    macro_rules! go {
        ($x:expr) => {
            match check(chk, cc, $x)? {
                Ok(r) => r,
                Err(f) => return Ok(Err(f)),
            }
        };
    }
    let r = match e_view {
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
    cc.cache.insert(key, r);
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
    cc.trace(chk, Class::OutOfScopeFVar, Piece::Term(x));
    Ok(Err(CheckFail::OutOfScope))
}

/// `findLocalDeclDependsOn` for the free variable `x` of the local context `lctx`: whether its type (or value) depends on
/// one of `on`.
pub(crate) fn local_decl_depends_on<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    lctx: &crate::Lctx,
    x: ExprId,
    on: &[u32],
) -> bool {
    let Some(d) = C::local_decl_in(chk, lctx, x) else {
        return false;
    };
    // `generalizeNondepLet := true`, the default both callers keep (`CheckAssignment.checkMVar`
    // and `MkBinding.collectForwardDeps`): a nondependent `let`'s value, which its declaration here
    // doesn't have, is ignored, as the binder it becomes is a `fun`/`∀`. A `do` block's join point
    // `__do_jp` is one, whose value (the continuation) mentions the block's earlier variables.
    match d.value {
        Some(v) => depends_on(chk, &[d.ty, v], on),
        None => depends_on(chk, &[d.ty], on),
    }
}

/// `DependsOn.main` for each of `es`, one after the other in one state: whether one mentions one of the variables with the
/// codes `on`, or an unassigned metavariable whose local context has one.
pub(crate) fn depends_on<C: ArenaCtx>(chk: &mut Checker<'_, C>, es: &[ExprId], on: &[u32]) -> bool {
    /// At the metavariable `m`, which has no value.
    fn context_has<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId, on: &[u32]) -> bool {
        crate::ensure_mvar(chk, m);
        if let Some(d) = chk.ctx.mctx().decl(m) {
            return d.lctx.iter().any(|k| on.contains(k));
        }
        // (The default's local context has no variable.)
        C::undeclared_mvar(chk, m);
        false
    }
    let mut walk: Walk = Walk::over(es);
    // The applications that came to a metavariable, by `==`, for which binders' names don't count.
    let mut came = FxHashSet::default();
    while let Some(y) = walk.next(&chk.st, |_, n| n.has_expr_mvar() || n.has_fvar()) {
        match chk.st.expr_view(y) {
            ExprView::FVar(_) => {
                if lctx_code(chk, y).is_some_and(|k| on.contains(&k)) {
                    return true;
                }
            }
            ExprView::MVar(_) => {
                crate::ensure_mvar(chk, y);
                match chk.ctx.mctx().value(y) {
                    Some(v) => walk.also(v),
                    None if context_has(chk, y, on) => return true,
                    None => {}
                }
            }
            ExprView::App(..) => {
                // `DependsOn.visitMain`: at a metavariable applied, what it is instantiated to.
                walk.past();
                let mut args = Vec::new();
                let f = chk.st.app_spine(y, &mut args);
                if matches!(chk.st.expr_view(f), ExprView::MVar(_)) {
                    let y2 = inst(chk, y);
                    if chk.st.app_head(y2) != f {
                        // (It goes on there whether that was there before or not, so a panic comes again.)
                        if !matches!(chk.st.expr_view(y2), ExprView::MVar(_)) {
                            walk.also(y2);
                        } else if came.insert(crate::eqv_key_of(chk, y)) && context_has(chk, y2, on)
                        {
                            return true;
                        }
                        continue;
                    }
                }
                args.iter().rev().for_each(|&a| walk.also(a));
                walk.also(f);
            }
            _ => {}
        }
    }
    false
}

/// `CheckAssignment.checkMVar m`
fn check_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, cc: &mut CheckCtx, m: ExprId) -> R<CR> {
    if m == cc.mvar {
        cc.trace_occurs(chk);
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
        return crate::error::throw(chk, crate::Throw::UnknownMVar(m));
    };
    if cc.has_ctx_locals {
        return Ok(Err(CheckFail::Failure));
    }
    if let Some(da) = chk.ctx.mctx().delayed(m).cloned()
        && !occurs_check(chk, cc.mvar, da.pending)
    {
        cc.trace_occurs(chk);
        return Ok(Err(CheckFail::Failure));
    }
    let target = chk.ctx.mctx().decls()[cc.idx].lctx.clone();
    let except = lctx_codes(chk, &cc.fvars);
    if crate::MCtx::lctx_sub_prefix(&d.lctx, &target, &except) {
        return Ok(Ok(m));
    }
    if chk.ctx.mctx().read_only(&d)
        || d.kind == crate::MVarKind::SyntheticOpaque
        || !chk.ctx.config().ctx_approx
        || !crate::MCtx::lctx_sub_prefix(&target, &d.lctx, &[])
    {
        cc.trace(chk, Class::ReadOnlyMVar, Piece::Term(m));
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
            .mk_fresh_aux_mvar(&mut chk.st, ty, lctx, Natural::ZERO);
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
    let ty = crate::infer::infer_type(chk, mvar)?;
    let idx = crate::decl_index(chk, mvar)?;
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
    crate::mk_binding::mk_lambda_fvars(chk, ys, v, true)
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
    match chk.st.expr(f).shape() {
        Shape::Lam(..) => true,
        Shape::MData(_, b) => is_head_beta_target_fn(chk, b),
        _ => false,
    }
}

/// `checkTypesAndAssign mvar v`
fn check_types_and_assign<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    v: Value,
) -> R<bool> {
    if !C::traces(chk, Class::CheckTypes) {
        return check_types_and_assign_inner(chk, mvar, v);
    }
    // (What the node says is made first.)
    let types = [mvar, v.e].map(|e| crate::infer::infer_type(chk, e));
    let [mty, vty] = match types {
        [Ok(mty), Ok(vty)] => [mty, vty],
        [Err(stop), _] | [_, Err(stop)] => {
            C::trace_push(chk, trace::Event::Lost);
            return Err(stop);
        }
    };
    let says = || {
        [
            Piece::Text("("),
            Piece::Term(mvar),
            Piece::Text(" : "),
            Piece::Term(mty),
            Piece::Text(") := ("),
            Piece::Term(v.e),
            Piece::Text(" : "),
            Piece::Term(vty),
            Piece::Text(")"),
        ]
    };
    trace::node(chk, Class::CheckTypes, says, |chk| {
        check_types_and_assign_inner(chk, mvar, v)
    })
}

fn check_types_and_assign_inner<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    value: Value,
) -> R<bool> {
    chk.ctx.called(crate::beats::ASSIGN);
    let v = value.e;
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
                chk.ctx
                    .mctx_mut()
                    .assign_value(mvar, Value { e: v, ..value });
                return Ok(true);
            }
        }
        // `synthInstanceTypedMVarAndUnify mvar v`: the instance synthesized now, the candidate
        // then required to be definitionally equal to it.
        return crate::defeq::check_point(chk, |chk| {
            const REJECTED: &str = "failure when assigning instance metavariable with type";
            if !C::synth_pending(chk, mvar)? {
                diagnose(chk, || {
                    [
                        Piece::Text(REJECTED),
                        Piece::Indented(d.ty),
                        Piece::Text("\nthe candidate value"),
                        Piece::Indented(v),
                        Piece::Text(
                            "\nwas rejected and the instance could not be synthesized directly.\n",
                        ),
                        Piece::Text(
                            "Workaround: `set_option backward.isDefEq.respectTransparency.instanceSearchTypes false`",
                        ),
                    ]
                });
                return Ok(false);
            }
            let synthesized = inst(chk, mvar);
            let same = is_expr_def_eq_aux(chk, v, synthesized)?;
            if !same {
                diagnose(chk, || {
                    [
                        Piece::Text(REJECTED),
                        Piece::Indented(d.ty),
                        Piece::Text("\nthe rejected candidate value"),
                        Piece::Indented(v),
                        Piece::Text("\nis not definitionally equal to the synthesized instance"),
                        Piece::Indented(synthesized),
                        Piece::Text(
                            "\nWorkaround: `set_option backward.isDefEq.respectTransparency.instanceSearchTypes false`",
                        ),
                    ]
                });
            }
            Ok(same)
        });
    }
    let mty = d.ty;
    let vty = crate::infer::infer_type(chk, v)?;
    let ok = if flags.respect_transparency_types && flags.respect_transparency {
        let cfg = implicit_config_traced(chk);
        C::with_config(chk, cfg, |chk| implicit_types_agree(chk, mty, vty))?
    } else {
        let cfg = infer_type_config(chk.ctx.config());
        C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, mty, vty))?
    };
    if ok {
        chk.ctx.mctx_mut().assign_value(mvar, value);
    }
    Ok(ok)
}

/// `checkTypesAndAssign`'s comparison under `withImplicitConfig`. Where the types differ, `diagnostics` says whether they do with
/// `.default` too.
fn implicit_types_agree<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mty: ExprId,
    vty: ExprId,
) -> R<bool> {
    if is_expr_def_eq_aux(chk, mty, vty)? {
        return Ok(true);
    }
    if chk.counts.is_some() {
        let cfg = infer_type_config(chk.ctx.config());
        if C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, mty, vty))? {
            diagnose(chk, || {
                [
                    Piece::Text("failure when assigning metavariable with type"),
                    Piece::Indented(mty),
                    Piece::Text("\nwhich is not definitionally equal to"),
                    Piece::Indented(vty),
                    Piece::Text(
                        "\nwhen using `.implicit` transparency, but it is with `.default`.\n",
                    ),
                    Piece::Text(
                        "Workaround: `set_option backward.isDefEq.respectTransparency.types false`",
                    ),
                ]
            });
        }
    }
    Ok(false)
}

/// `if (← isDiagnosticsEnabled) then trace[diagnostics] "…"`
fn diagnose<C: ArenaCtx, const N: usize>(
    chk: &mut Checker<'_, C>,
    pieces: impl FnOnce() -> [Piece; N],
) {
    if chk.counts.is_some() {
        trace::line(chk, Class::Diagnostics, pieces);
    }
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
            // `mvarId.isInstanceTyped <||> mvarId.isReadOnlyOrSyntheticOpaque`
            let idx = crate::decl_index(chk, e)?;
            Ok(chk.ctx.mctx().decls()[idx].instance_typed || !crate::is_assignable(chk, e)?)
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

/// `trace[class] "<before>{mvar} {args} := {v}"`
fn trace_assigned<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    class: Class,
    before: &'static str,
    mvar: ExprId,
    args: &[ExprId],
    v: ExprId,
) {
    trace::line(chk, class, || {
        [
            Piece::Text(before),
            Piece::Term(mvar),
            Piece::Text(" "),
            Piece::list(args),
            Piece::Text(" := "),
            Piece::Term(v),
        ]
    });
}

/// `trace[class] "{mvar} := {v}"`
fn trace_value<C: ArenaCtx>(chk: &mut Checker<'_, C>, class: Class, mvar: ExprId, v: ExprId) {
    trace::line(chk, class, || {
        [Piece::Term(mvar), Piece::Text(" := "), Piece::Term(v)]
    });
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
        trace_assigned(chk, Class::FoApprox, "", mvar, args, v);
        v = head_beta(chk, v);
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
/// `checkedAssignImpl`): `v`, as `checkAssignment` fixes it, assigned to `mvar` when the check succeeds,
/// whatever value it has.
pub fn checked_assign<C: ArenaCtx>(chk: &mut Checker<'_, C>, mvar: ExprId, v: ExprId) -> R<bool> {
    let n = chk.st.expr(v);
    // (`checkAssignment` takes such a value before it asks for the declaration.)
    if !n.has_expr_mvar() && !n.has_fvar() {
        chk.ctx.mctx_mut().assign(mvar, v);
        return Ok(true);
    }
    let idx = crate::decl_index(chk, mvar)?;
    let Some(v) = check_assignment(chk, idx, mvar, &[], v)? else {
        return Ok(false);
    };
    chk.ctx.mctx_mut().assign_value(mvar, v);
    Ok(true)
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
        let Some(v) = check_assignment(chk, idx, mvar, &[], v)? else {
            return Ok(false);
        };
        trace_value(chk, Class::ConstApprox, mvar, v.e);
        check_types_and_assign(chk, mvar, v)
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
    let (ty, takes_all) = (d.ty, d.num_scope_args == Natural::from(args.len()));
    trace_assigned(chk, Class::ConstApprox, "", mvar, args, v);
    if !takes_all && !chk.ctx.config().const_approx {
        return Ok(false);
    }
    if pattern_prefix == 0 {
        return assign_const(chk, idx, mvar, args.len(), v);
    }
    let mut prefix: Vec<ExprId> = args[..pattern_prefix].to_vec();
    let Some(ty2) = instantiate_forall(chk, ty, &prefix)? else {
        let text = "invalid instantiateForall, too many parameters";
        return crate::error::throw(chk, crate::Throw::Text(text));
    };
    let suffix = args.len() - prefix.len();
    forall_bounded_telescope(chk, ty2, suffix, |chk, xs, _| {
        if xs.len() != suffix {
            return assign_const(chk, idx, mvar, args.len(), v);
        }
        // `go`: on a failure (`cont`), the last argument of the prefix moves into the value.
        let mut w = mk_lambda_fvars_with_let_deps(chk, xs, v)?;
        loop {
            trace_assigned(
                chk,
                Class::IsDefEq,
                "processConstApprox.go ",
                mvar,
                &prefix,
                w,
            );
            if let Some(w_new) = check_assignment(chk, idx, mvar, &prefix, w)? {
                let w_new = w_new.under(chk, &prefix)?;
                let ok = if prefix.iter().any(|&a| in_mvar_lctx(chk, idx, a)) {
                    crate::check::is_type_correct(chk, w_new.e)?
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
    let says = || [Piece::Term(mvar_app), Piece::Text(" := "), Piece::Term(v)];
    trace::node(chk, Class::Assign, says, |chk| {
        process_assignment_inner(chk, mvar_app, v)
    })
}

fn process_assignment_inner<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar_app: ExprId,
    v: ExprId,
) -> R<bool> {
    let (mvar, mut args) = crate::app_spine_small(&chk.st, mvar_app);
    let idx = crate::decl_index(chk, mvar)?;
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
    chk.ctx.called(crate::beats::PROCESS_ASSIGNMENT);
    match check_assignment(chk, idx, mvar, &args, v)? {
        None => use_fo_approx(chk, idx, mvar, &args, args.len(), v0),
        Some(v) => {
            trace_assigned(chk, Class::BeforeMkLambda, "", mvar, &args, v.e);
            let v = v.under(chk, &args)?;
            if use_quasi && !crate::check::is_type_correct(chk, v.e)? {
                trace_value(chk, Class::TypeError, mvar, v.e);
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
    let idx = crate::decl_index(chk, mvar)?;
    let d = chk.ctx.mctx().decls()[idx].clone();
    // (The arguments' comparison may have assigned it and then failed: Lean's `isAssignable`
    // doesn't ask, and the constant function takes that value's place.)
    if !crate::is_assignable(chk, mvar)? {
        return Ok(false);
    }
    if d.num_scope_args == Natural::from(a1.len()) || chk.ctx.config().const_approx {
        // `?m := fun xs => ?n`, `?n` an auxiliary metavariable of `?m xs`'s type.
        let app = chk.st.mk_apps(mvar, a1);
        let ty = crate::infer::infer_type(chk, app)?;
        let n =
            chk.ctx
                .mctx_mut()
                .mk_fresh_aux_mvar(&mut chk.st, ty, d.lctx.clone(), Natural::ZERO);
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
