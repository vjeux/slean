//! Metavariable assignment of Meta's unifier (Lean v4.36.0's `src/Lean/Meta/ExprDefEq.lean`:
//! `processAssignment`, `processAssignment'`, `processAssignmentFOApprox`, `checkAssignment` and
//! `CheckAssignmentQuick`, `typeOccursCheck`, `mkLambdaFVarsWithLetDeps`, `checkTypesAndAssign`,
//! `isDefEqMVarSelf`; Copyright (c) 2019 Microsoft Corporation, Apache 2.0) over the native
//! metavariable context. What would make an auxiliary metavariable (constant approximation,
//! `elimMVarDeps`, context approximation) or synthesize an instance declines.

use crate::defeq::{
    LB, check_point, implicit_config, infer_type_config, instances_config, is_def_eq_args,
    is_expr_def_eq_aux,
};
use crate::{ArenaCtx, beta_rev, decline, inst};
use rustc_hash::FxHashSet;
use slean_kernel::ctx::FOREIGN_FVAR;
use slean_kernel::{Checker, R};
use slean_term::{ExprId, ExprView, FVarId, Terms as _, TermsMut as _};

/// The foreign free variable index of `e`, when it is one.
pub(crate) fn foreign_index<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<u32> {
    match chk.st.expr_view(e) {
        ExprView::FVar(FVarId(i)) if i & FOREIGN_FVAR != 0 => Some(i & !FOREIGN_FVAR),
        _ => None,
    }
}

/// Whether the free variable `e` is in the local context of the metavariable declared at `idx`.
fn in_mvar_lctx<C: ArenaCtx>(chk: &Checker<'_, C>, idx: usize, e: ExprId) -> bool {
    foreign_index(chk, e).is_some_and(|k| chk.ctx.mctx().decls()[idx].scope.contains(&k))
}

/// `simpAssignmentArg arg`: instantiated when its head has metavariables, then without metadata
/// and with `let` variables replaced by their values.
fn simp_assignment_arg<C: ArenaCtx>(chk: &mut Checker<'_, C>, arg: ExprId) -> ExprId {
    let head = chk.st.app_head(arg);
    let mut e = if chk.st.expr(head).has_expr_mvar() {
        inst(chk, arg)
    } else {
        arg
    };
    loop {
        match chk.st.expr_view(e) {
            ExprView::MData(_, x) => e = x,
            ExprView::FVar(_) => match chk.local_decl(e).and_then(|d| d.value) {
                Some(v) => e = v,
                None => return e,
            },
            _ => return e,
        }
    }
}

/// `occursCheck mvar e`: `mvar` does not occur in `e` (assigned metavariables instantiated).
fn occurs_check<C: ArenaCtx>(chk: &mut Checker<'_, C>, mvar: ExprId, e: ExprId) -> bool {
    if !chk.st.expr(e).has_expr_mvar() {
        return true;
    }
    let e = inst(chk, e);
    !mentions(chk, e, mvar)
}

/// Whether the term `x` occurs in `e`.
fn mentions<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, x: ExprId) -> bool {
    let mut stack = vec![e];
    let mut seen: FxHashSet<ExprId> = FxHashSet::default();
    while let Some(y) = stack.pop() {
        if y == x {
            return true;
        }
        if !seen.insert(y) {
            continue;
        }
        match chk.st.expr_view(y) {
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
    false
}

/// The unassigned metavariables of `e` (instantiated).
fn mvars_of<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    let mut seen: FxHashSet<ExprId> = FxHashSet::default();
    while let Some(y) = stack.pop() {
        if !chk.st.expr(y).has_expr_mvar() || !seen.insert(y) {
            continue;
        }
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
    out
}

/// The outcome of `checkAssignment`.
enum Checked {
    Ok(ExprId),
    Fail,
}

/// `checkAssignment mvar xs v`, with `v` instantiated (`processAssignment` enforces it): the free
/// variables of `v` in `?m`'s local context or among `xs`, its metavariables declared in a
/// sub-prefix of `?m`'s local context (minus `xs`), `?m` not among them nor in their types.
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
    // `CheckAssignmentQuick.check`, and `CheckAssignment.check` where it fails: no free variable
    // out of scope (a `let` variable would be unfolded: declined), no metavariable with a larger
    // local context (an auxiliary one would be made: declined) or `?m` itself.
    let mut stack = vec![v];
    let mut seen: FxHashSet<ExprId> = FxHashSet::default();
    while let Some(y) = stack.pop() {
        if (!chk.st.expr(y).has_expr_mvar() && !chk.st.expr(y).has_fvar()) || !seen.insert(y) {
            continue;
        }
        match chk.st.expr_view(y) {
            ExprView::FVar(_) => {
                if in_mvar_lctx(chk, idx, y) {
                    continue;
                }
                if let Some(d) = chk.local_decl(y)
                    && d.value.is_some()
                {
                    return decline("checkAssignment: a let variable out of scope would unfold");
                }
                if xs.contains(&y) {
                    continue;
                }
                // An application with this argument may still head-beta reduce (`check`'s
                // retry): declined when the term has a beta redex.
                return Ok(Checked::Fail);
            }
            ExprView::MVar(_) => {
                if y == mvar {
                    return Ok(Checked::Fail);
                }
                let Some(j) = chk.ctx.mctx().decl_index(y) else {
                    return decline("checkAssignment: a metavariable the question did not decode");
                };
                if !C::lctx_sub_prefix(chk, j, idx, xs) {
                    let mctx = chk.ctx.mctx();
                    let d = &mctx.decls()[j];
                    if mctx.read_only(d) || d.kind == crate::MVarKind::SyntheticOpaque {
                        return Ok(Checked::Fail);
                    }
                    return decline(
                        "checkAssignment: context approximation (an auxiliary metavariable)",
                    );
                }
                if xs.iter().any(|&x| in_mvar_lctx(chk, j, x)) {
                    return decline("mkLambdaFVars: elimMVarDeps would make a metavariable");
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
            ExprView::Let(_, t, x, b, _) => {
                stack.push(t);
                stack.push(x);
                stack.push(b);
            }
            ExprView::MData(_, z) | ExprView::Proj(_, _, z) => stack.push(z),
            _ => {}
        }
    }
    // `typeOccursCheck`: `?m` in the type of none of `v`'s metavariables.
    for m in mvars_of(chk, v) {
        if let Some(ty) = chk.ctx.mctx().decl(m).map(|d| d.ty)
            && !occurs_check(chk, mvar, ty)
        {
            return Ok(Checked::Fail);
        }
    }
    Ok(Checked::Ok(v))
}

/// `mkLambdaFVarsWithLetDeps xs v`: `fun xs => v`, eta-reduced at each binder (`etaReduce :=
/// true`), binder types head-beta reduced. `let` variables between the `xs` decline.
fn mk_lambda_fvars_with_let_deps<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    v: ExprId,
) -> R<ExprId> {
    if xs.is_empty() {
        return Ok(v);
    }
    if xs.len() > 1 && C::let_decls_between(chk, xs[0], xs[xs.len() - 1]) {
        return decline("mkLambdaFVarsWithLetDeps: let declarations between the variables");
    }
    let mut decls = Vec::with_capacity(xs.len());
    for &x in xs {
        let Some(d) = chk.local_decl(x) else {
            return decline("mkLambdaFVars: an unknown free variable");
        };
        if d.value.is_some() {
            return decline("mkLambdaFVars: a let variable");
        }
        decls.push(d);
    }
    let mut e = chk.abstract_fvars(v, xs);
    for i in (0..xs.len()).rev() {
        let d = &decls[i];
        let ty = head_beta(chk, d.ty);
        let ty = chk.abstract_fvars(ty, &xs[..i]);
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

/// `e.headBeta`
pub(crate) fn head_beta<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let mut args = Vec::new();
    let f = chk.st.app_spine(e, &mut args);
    if args.is_empty() || !is_head_beta_target_fn(chk, f) {
        return e;
    }
    beta_rev(chk, f, &args, false)
}

/// `isHeadBetaTargetFn false f`
fn is_head_beta_target_fn<C: ArenaCtx>(chk: &Checker<'_, C>, f: ExprId) -> bool {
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
    if crate::tracing() {
        let (a, b) = (chk.pp(mvar), chk.pp(v));
        crate::trace(|| format!("  assign? {a} := {b}"));
    }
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
        return decline("checkTypesAndAssign: synthInstanceTypedMVarAndUnify");
    }
    let mty = d.ty;
    let vty = crate::infer::infer_type(chk, v)?;
    let ok = if flags.respect_transparency_types && flags.respect_transparency {
        let cfg = implicit_config(chk.ctx.config());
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
        ExprView::MVar(_) => match chk.ctx.mctx().decl(e) {
            Some(d) => Ok(d.instance_typed || !crate::is_assignable(chk, e)),
            None => decline("spineMVarsAdmissible: an unknown metavariable"),
        },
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
        implicit_config(chk.ctx.config())
    } else {
        infer_type_config(chk.ctx.config())
    };
    if !C::with_config(chk, higher, |chk| is_expr_def_eq_aux(chk, mty, vty))? {
        return Ok(false);
    }
    // `forallTelescope mvarType`: a fresh free variable per binder.
    let mut ty = mty;
    let mut xs = Vec::new();
    while let ExprView::Pi(n, dom, body, bi) = chk.st.expr_view(ty) {
        chk.ctx.mctx_mut().bump_fresh();
        let x = chk.mk_local_decl(n, dom, bi);
        xs.push(x);
        ty = chk.instantiate_body(body, x);
    }
    let app = chk.st.mk_apps(v, &xs);
    let app_ty = crate::infer::infer_type(chk, app)?;
    let cfg = instances_config(chk.ctx.config());
    C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, ty, app_ty))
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

/// `forallBoundedTelescope ty n`: the free variables of `ty`'s first `n` binders (fewer when it
/// has fewer, after `whnf`), each a fresh name.
pub(crate) fn forall_bounded_telescope<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    n: usize,
) -> R<Vec<ExprId>> {
    let mut xs = Vec::new();
    let mut t = ty;
    while xs.len() < n {
        if !matches!(chk.st.expr_view(t), ExprView::Pi(..)) {
            let w = chk.whnf(t)?;
            if !matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
                break;
            }
            t = w;
        }
        let ExprView::Pi(name, d, b, bi) = chk.st.expr_view(t) else {
            unreachable!()
        };
        chk.ctx.mctx_mut().bump_fresh();
        let x = chk.mk_local_decl(name, d, bi);
        xs.push(x);
        t = chk.instantiate_body(b, x);
    }
    Ok(xs)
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
    let xs = forall_bounded_telescope(chk, ty, n)?;
    if xs.len() != n {
        return Ok(false);
    }
    let v = mk_lambda_fvars_with_let_deps(chk, &xs, v)?;
    match check_assignment(chk, idx, mvar, &[], v)? {
        Checked::Fail => Ok(false),
        Checked::Ok(v) => check_types_and_assign(chk, mvar, v),
    }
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
    if pattern_prefix == 0 {
        return assign_const(chk, idx, mvar, args.len(), v);
    }
    let mut prefix: Vec<ExprId> = args[..pattern_prefix].to_vec();
    let Some(ty2) = instantiate_forall(chk, ty, &prefix)? else {
        return decline("processConstApprox: instantiateForall: too many parameters");
    };
    let suffix = args.len() - prefix.len();
    let xs = forall_bounded_telescope(chk, ty2, suffix)?;
    if xs.len() != suffix {
        return assign_const(chk, idx, mvar, args.len(), v);
    }
    // `go`: on a failure (`cont`), the last argument of the prefix moves into the value.
    let mut w = mk_lambda_fvars_with_let_deps(chk, &xs, v)?;
    loop {
        if let Checked::Ok(w_new) = check_assignment(chk, idx, mvar, &prefix, w)? {
            let w_new = mk_lambda_fvars_with_let_deps(chk, &prefix, w_new)?;
            if prefix.iter().any(|&a| in_mvar_lctx(chk, idx, a)) {
                return decline("processConstApprox: isTypeCorrect");
            }
            if check_types_and_assign(chk, mvar, w_new)? {
                return Ok(true);
            }
        }
        let Some(last) = prefix.pop() else {
            return assign_const(chk, idx, mvar, args.len(), v);
        };
        w = mk_lambda_fvars_with_let_deps(chk, &[last], w)?;
    }
}

/// `processAssignment mvarApp v`: `mvarApp`'s head an unassigned metavariable.
pub(crate) fn process_assignment<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar_app: ExprId,
    v: ExprId,
) -> R<bool> {
    let mut args = Vec::new();
    let mvar = chk.st.app_spine(mvar_app, &mut args);
    let Some(idx) = chk.ctx.mctx().decl_index(mvar) else {
        return decline("processAssignment: a metavariable the question did not decode");
    };
    let quasi = chk.ctx.config().quasi_pattern_approx;
    let mut i = 0;
    while i < args.len() {
        let arg = simp_assignment_arg(chk, args[i]);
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
                    return decline("processAssignment: quasiPatternApprox");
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
            let v = mk_lambda_fvars_with_let_deps(chk, &args, v)?;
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
    let Some(d) = chk.ctx.mctx().decl(mvar) else {
        return Ok(false);
    };
    let d_scope_args = d.num_scope_args;
    if !crate::is_assignable(chk, mvar) || chk.ctx.mctx().value(mvar).is_some() {
        return Ok(false);
    }
    if d_scope_args as usize == a1.len() || chk.ctx.config().const_approx {
        return decline("isDefEqMVarSelf: assignConst with an auxiliary metavariable");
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
