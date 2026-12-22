//! `letToHave` for `simpLet`: Lean/Meta/LetToHave.lean (Lean v4.36.0, Copyright Lean FRO, LLC,
//! Apache 2.0). A `let` whose body type-checks without unfolding its variable becomes a `have`:
//! the term is type-checked (only under the dependent `let`s, `Context.check`) with zeta-delta
//! tracking ([`Checker::zeta_track`]), at `all` transparency, in `withInferTypeConfig`.

use super::{SimpHost, with_cfg};
use crate::{Checker, Transparency, decline};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_kernel::R;
use slean_term::{ExprId, ExprView, LevelId, Terms as _, TermsMut as _};

/// `Result`: the transformed term and its type, when computed.
#[derive(Clone, Copy)]
struct Res {
    expr: ExprId,
    ty: Option<ExprId>,
}

impl Res {
    fn of(expr: ExprId) -> Res {
        Res { expr, ty: None }
    }
}

/// `State` and `Context`.
struct M {
    /// `count`: the `let`s made `have`s.
    count: usize,
    /// `results`
    results: FxHashMap<ExprId, Res>,
    /// `letFVars`: the dependent `let`s the visit is under (full type checking when any).
    let_fvars: Vec<ExprId>,
}

impl M {
    /// `Context.check`
    fn check(&self) -> bool {
        !self.let_fvars.is_empty()
    }
}

/// `hasDepLet e`: a dependent `let` in `e`.
fn has_dep_let<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    let mut seen = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::Let(_, _, _, _, false) => return true,
            ExprView::Let(_, t, v, b, true) => stack.extend([t, v, b]),
            ExprView::App(f, a) => stack.extend([f, a]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([t, b]),
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => stack.push(y),
            _ => {}
        }
    }
    false
}

/// `e.approxDepth ≤ d` (`Expr.Data`'s depth: a leaf's 0, a node's one more than its parts').
fn depth_at_most<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId, d: u32) -> bool {
    let parts: Vec<ExprId> = match chk.st.expr_view(e) {
        ExprView::App(f, a) => vec![f, a],
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => vec![t, b],
        ExprView::Let(_, t, v, b, _) => vec![t, v, b],
        ExprView::MData(_, y) | ExprView::Proj(_, _, y) => vec![y],
        _ => return true,
    };
    d > 0 && parts.into_iter().all(|p| depth_at_most(chk, p, d - 1))
}

/// `canSkip e maxDepth`
fn can_skip<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId, max_depth: u32) -> bool {
    let n = chk.st.expr(e);
    !n.has_fvar() && !n.has_expr_mvar() && depth_at_most(chk, e, max_depth) && !has_dep_let(chk, e)
}

/// `Result.type r`: computed when it was not, the cache updated.
fn res_type<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, r: Res) -> R<ExprId> {
    if let Some(t) = r.ty {
        return Ok(t);
    }
    let t = crate::infer::infer_type(chk, r.expr)?;
    m.results.insert(
        r.expr,
        Res {
            expr: r.expr,
            ty: Some(t),
        },
    );
    Ok(t)
}

/// `checkCache e k`: the cached result, else `k`'s (none computed for a term `canSkip` lets go,
/// at depth 2).
fn check_cache<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    m: &mut M,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>, &mut M) -> R<Res>,
) -> R<Res> {
    if let Some(&r) = m.results.get(&e) {
        return Ok(r);
    }
    let r = if can_skip(chk, e, 2) {
        Res::of(e)
    } else {
        k(chk, m)?
    };
    m.results.insert(e, r);
    Ok(r)
}

/// `visitDepExpr e`: the `let` variables `e` can unfold (through its free variables' types)
/// noted as unfolded.
fn visit_dep_expr<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<()> {
    let mut visited = FxHashSet::default();
    let mut work = vec![e];
    while let Some(x) = work.pop() {
        let x = crate::inst(chk, x);
        for fv in fvars_in_order(chk, x) {
            if visited.insert(fv) {
                let d = crate::infer::fvar_decl(chk, fv)?;
                // `isLetVar`: a `let`, not a `have`.
                if d.value.is_some()
                    && let (ExprView::FVar(f), Some(t)) =
                        (chk.st.expr_view(fv), &mut chk.zeta_track)
                {
                    t.insert(f);
                }
                work.push(d.ty);
            }
        }
    }
    Ok(())
}

/// `(collectFVars {} e).fvarIds`, in the order `CollectFVars` meets them.
fn fvars_in_order<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(_) => {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
            ExprView::App(f, a) => stack.extend([a, f]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([b, t]),
            ExprView::Let(_, t, v, b, _) => stack.extend([b, v, t]),
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => stack.push(y),
            _ => {}
        }
    }
    out
}

/// `checkMVar mvarId args`: a delayed-assigned metavariable's arguments for its `let` variables
/// visited as dependencies (all the `let`s under, for an invalid delayed assignment).
fn check_mvar<C: SimpHost>(chk: &mut Checker<'_, C>, m: &M, mv: ExprId, args: &[ExprId]) -> R<()> {
    crate::ensure_mvar(chk, mv);
    let Some(d) = chk.ctx.mctx().delayed(mv).cloned() else {
        return Ok(());
    };
    let fvars = d.fvars;
    if fvars.len() > args.len() {
        for &x in &m.let_fvars {
            if let (ExprView::FVar(f), Some(t)) = (chk.st.expr_view(x), &mut chk.zeta_track) {
                t.insert(f);
            }
        }
        return Ok(());
    }
    crate::ensure_mvar(chk, d.pending);
    let Some(lctx) = chk.ctx.mctx().decl(d.pending).map(|d| d.lctx.clone()) else {
        let unknown = crate::InferFailure::UnknownMVar(d.pending);
        return crate::infer::fail(chk, unknown, "letToHave: an unknown metavariable");
    };
    for (&fv, &arg) in fvars.iter().zip(args) {
        if C::local_decl_in(chk, &lctx, fv).is_some_and(|d| d.value.is_some()) {
            visit_dep_expr(chk, arg)?;
        }
    }
    Ok(())
}

/// `ensureType r`: under checking, `r`'s type a sort (`whnf`, the cache updated).
fn ensure_type<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, r: Res) -> R<Res> {
    if !m.check() {
        return Ok(r);
    }
    let t = res_type(chk, m, r)?;
    if matches!(chk.st.expr_view(t), ExprView::Sort(_)) {
        return Ok(Res {
            expr: r.expr,
            ty: Some(t),
        });
    }
    let w = chk.whnf(t)?;
    let ExprView::Sort(_) = chk.st.expr_view(w) else {
        return decline("letToHave: type expected");
    };
    let r = Res {
        expr: r.expr,
        ty: Some(w),
    };
    m.results.insert(r.expr, r);
    Ok(r)
}

/// `visitApp e f a`
fn visit_app<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, f: Res, a: Res) -> R<Res> {
    let e = chk.st.mk_app(f.expr, a.expr);
    if !m.check() {
        return Ok(Res::of(e));
    }
    let mut ft = res_type(chk, m, f)?;
    if !matches!(chk.st.expr_view(ft), ExprView::Pi(..)) {
        ft = chk.whnf(ft)?;
    }
    let ExprView::Pi(_, d, b, _) = chk.st.expr_view(ft) else {
        return decline("letToHave: function expected");
    };
    let at = res_type(chk, m, a)?;
    if !crate::defeq::is_def_eq(chk, d, at)? {
        return decline("letToHave: application type mismatch");
    }
    let ty = chk.instantiate_body(b, a.expr);
    Ok(Res {
        expr: e,
        ty: Some(ty),
    })
}

/// `visitType e`
fn visit_type<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId) -> R<Res> {
    let r = visit(chk, m, e)?;
    ensure_type(chk, m, r)
}

/// `visitAppArgs e`: under checking each prefix of the application cached.
fn visit_app_args<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId) -> R<Res> {
    if m.check() {
        let (head, args) = super::spine(chk, e);
        if matches!(chk.st.expr_view(head), ExprView::MVar(_)) {
            check_mvar(chk, m, head, &args)?;
        }
        go(chk, m, e)
    } else {
        Ok(Res::of(go_unchecked(chk, m, e)?))
    }
}

/// `visitAppArgs.go`
fn go<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId) -> R<Res> {
    let ExprView::App(f, a) = chk.st.expr_view(e) else {
        return visit(chk, m, e);
    };
    let fr = check_cache(chk, m, f, |chk, m| go(chk, m, f))?;
    let ar = visit(chk, m, a)?;
    visit_app(chk, m, fr, ar)
}

/// `visitAppArgs.go'`
fn go_unchecked<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId) -> R<ExprId> {
    let ExprView::App(f, a) = chk.st.expr_view(e) else {
        return Ok(visit(chk, m, e)?.expr);
    };
    let f2 = go_unchecked(chk, m, f)?;
    let a2 = visit(chk, m, a)?.expr;
    Ok(chk.st.mk_app(f2, a2))
}

/// `visitForall e`
fn visit_forall<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId) -> R<Res> {
    if can_skip(chk, e, 5) {
        return Ok(Res::of(e));
    }
    under_binders(chk, |chk| visit_foralls(chk, m, e))
}

/// Runs `k`, which opens binders, without local instances (`withLCtx lctx {}`).
fn under_binders<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    let bare = chk.ctx.mctx().current_lctx().without_insts();
    C::with_lctx(chk, &bare, |chk| crate::synth::scoped(chk, k))
}

/// [`visit_forall`]'s `go`.
fn visit_foralls<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId) -> R<Res> {
    let mut fvars: Vec<ExprId> = Vec::new();
    let mut doms: Vec<Res> = Vec::new();
    let mut t = e;
    let body = loop {
        if chk.st.expr(t).loose_bvar_range() == 0
            && let Some(&r) = m.results.get(&t)
        {
            break r;
        }
        match chk.st.expr_view(t) {
            ExprView::Pi(n, d, b, bi) => {
                let d = chk.instantiate_rev(d, &fvars);
                let dr = visit_type(chk, m, d)?;
                let x = super::fresh_local(chk, n, dr.expr, bi, None);
                crate::synth::enter_binders(chk, &[x]);
                fvars.push(x);
                doms.push(dr);
                t = b;
            }
            _ => {
                let b = chk.instantiate_rev(t, &fvars);
                break visit(chk, m, b)?;
            }
        }
    };
    let e2 = chk.mk_binding(&fvars, body.expr, false, false);
    if !m.check() {
        return Ok(Res::of(e2));
    }
    let bt = ensure_type(chk, m, body)?.ty.expect("a checked type");
    let mut u = sort_level(chk, bt)?;
    for &d in doms.iter().rev() {
        let dt = res_type(chk, m, d)?;
        let du = sort_level(chk, dt)?;
        u = crate::level::mk_level_imax_prime(chk, du, u);
    }
    let ty = chk.st.mk_sort(u);
    Ok(Res {
        expr: e2,
        ty: Some(ty),
    })
}

/// `t.sortLevel!`
fn sort_level<C: SimpHost>(chk: &Checker<'_, C>, t: ExprId) -> R<LevelId> {
    match chk.st.expr_view(t) {
        ExprView::Sort(u) => Ok(u),
        _ => decline("letToHave: a sort expected"),
    }
}

/// `visitLambdaLet e`: the whole telescope entered, each `let`'s value checked against its type
/// under the dependent `let`s; `finalize` makes `have`s of the `let`s whose variable did not
/// unfold.
fn visit_lambda_let<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId) -> R<Res> {
    if can_skip(chk, e, 5) {
        return Ok(Res::of(e));
    }
    let saved = m.let_fvars.clone();
    let r = under_binders(chk, |chk| {
        let mut fvars: Vec<ExprId> = Vec::new();
        // Each variable's declaration (its name, type, value, binder, nondependence).
        let mut decls = Vec::new();
        let mut t = e;
        loop {
            match chk.st.expr_view(t) {
                ExprView::Lam(n, d, b, bi) => {
                    let d = chk.instantiate_rev(d, &fvars);
                    let dr = visit_type(chk, m, d)?;
                    let x = super::fresh_local(chk, n, dr.expr, bi, None);
                    crate::synth::enter_binders(chk, &[x]);
                    fvars.push(x);
                    decls.push((n, dr.expr, None, bi, false));
                    t = b;
                }
                ExprView::Let(n, ty, v, b, nondep) => {
                    let ty = chk.instantiate_rev(ty, &fvars);
                    let v = chk.instantiate_rev(v, &fvars);
                    let tr = visit_type(chk, m, ty)?;
                    let vr = visit(chk, m, v)?;
                    if m.check() {
                        let vt = res_type(chk, m, vr)?;
                        if !crate::defeq::is_def_eq(chk, tr.expr, vt)? {
                            return decline("letToHave: invalid let declaration");
                        }
                    }
                    // A `have`'s value is hidden (`LocalDecl.value?`).
                    let value = (!nondep).then_some(vr.expr);
                    let x =
                        super::fresh_local(chk, n, tr.expr, slean_term::BinderInfo::Default, value);
                    crate::synth::enter_binders(chk, &[x]);
                    fvars.push(x);
                    decls.push((
                        n,
                        tr.expr,
                        Some(vr.expr),
                        slean_term::BinderInfo::Default,
                        nondep,
                    ));
                    if !nondep {
                        m.let_fvars.push(x);
                    }
                    t = b;
                }
                _ => {
                    let b = chk.instantiate_rev(t, &fvars);
                    let body = visit(chk, m, b)?;
                    break finalize(chk, m, &fvars, &decls, body);
                }
            }
        }
    });
    m.let_fvars = saved;
    r
}

/// `visitLambdaLet.finalize`
#[allow(clippy::type_complexity)]
fn finalize<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    m: &mut M,
    fvars: &[ExprId],
    decls: &[(
        slean_term::NameId,
        ExprId,
        Option<ExprId>,
        slean_term::BinderInfo,
        bool,
    )],
    body: Res,
) -> R<Res> {
    let mut expr = chk.abstract_fvars(body.expr, fvars);
    let mut ty = body.ty.map(|t| chk.abstract_fvars(t, fvars));
    for i in (0..fvars.len()).rev() {
        let (n, t, v, bi, nondep) = decls[i];
        let t = chk.abstract_fvars(t, &fvars[..i]);
        match v {
            None => {
                expr = chk.st.mk_lam(n, t, expr, bi);
                ty = ty.map(|ty| chk.st.mk_pi(n, t, ty, bi));
            }
            Some(v) => {
                let nondep = nondep || {
                    let ExprView::FVar(f) = chk.st.expr_view(fvars[i]) else {
                        unreachable!("a variable")
                    };
                    let unfolded = chk.zeta_track.as_ref().is_some_and(|z| z.contains(f));
                    if !unfolded {
                        m.count += 1;
                    }
                    !unfolded
                };
                let v = chk.abstract_fvars(v, &fvars[..i]);
                expr = chk.st.mk_let(n, t, v, expr, nondep);
                ty = ty.map(|ty| {
                    if chk.has_loose_bvar(ty, 0) {
                        chk.st.mk_let(n, t, v, ty, nondep)
                    } else {
                        chk.lower_loose_bvars(ty, 1, 1)
                    }
                });
            }
        }
    }
    Ok(Res { expr, ty })
}

/// `visitProj e structName idx struct`: under checking, the projection's type (`inferType`, its
/// annotations cleaned up).
fn visit_proj<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId, s: Res) -> R<Res> {
    let ExprView::Proj(n, i, _) = chk.st.expr_view(e) else {
        unreachable!("a projection")
    };
    let e2 = chk.st.mk_proj(n, i, s.expr);
    if !m.check() {
        return Ok(Res::of(e2));
    }
    let t = crate::infer::infer_type(chk, e2)?;
    let t = crate::simp_arith::cleanup_annotations(chk, t);
    Ok(Res {
        expr: e2,
        ty: Some(t),
    })
}

/// `visit e`
fn visit<C: SimpHost>(chk: &mut Checker<'_, C>, m: &mut M, e: ExprId) -> R<Res> {
    match chk.st.expr_view(e) {
        ExprView::BVar(_) => decline("letToHave: unexpected bound variable"),
        ExprView::FVar(_) => match chk.local_decl(e) {
            Some(d) => Ok(Res {
                expr: e,
                ty: Some(d.ty),
            }),
            None => decline("letToHave: unknown free variable"),
        },
        ExprView::MVar(_) => {
            let Some(t) = chk.ctx.mvar_type(&mut chk.st, e) else {
                return decline("letToHave: unknown metavariable");
            };
            if m.check() {
                check_mvar(chk, m, e, &[])?;
            }
            Ok(Res {
                expr: e,
                ty: Some(t),
            })
        }
        ExprView::Sort(u) => {
            let su = chk.st.mk_succ(u);
            Ok(Res {
                expr: e,
                ty: Some(chk.st.mk_sort(su)),
            })
        }
        ExprView::Const(..) => {
            if !m.check() {
                return Ok(Res::of(e));
            }
            let t = crate::infer::infer_type(chk, e)?;
            Ok(Res {
                expr: e,
                ty: Some(t),
            })
        }
        ExprView::App(..) => check_cache(chk, m, e, |chk, m| visit_app_args(chk, m, e)),
        ExprView::Pi(..) => check_cache(chk, m, e, |chk, m| visit_forall(chk, m, e)),
        ExprView::Lam(..) | ExprView::Let(..) => {
            check_cache(chk, m, e, |chk, m| visit_lambda_let(chk, m, e))
        }
        ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_) => {
            let t = crate::infer::infer_type(chk, e)?;
            Ok(Res {
                expr: e,
                ty: Some(t),
            })
        }
        ExprView::MData(k, x) => {
            let r = visit(chk, m, x)?;
            let e2 = if r.expr == x {
                e
            } else {
                chk.st.mk_mdata(k, r.expr)
            };
            Ok(Res { expr: e2, ty: r.ty })
        }
        ExprView::Proj(_, _, x) => check_cache(chk, m, e, |chk, m| {
            let s = visit(chk, m, x)?;
            visit_proj(chk, m, e, s)
        }),
    }
}

/// `letToHave e`: `e`'s metavariables instantiated, then, when it has a dependent `let`
/// (`hasDepLet`), visited with zeta-delta tracking (`withTrackingZetaDelta`: its unfoldings
/// recorded afresh) at `all` transparency, in `withInferTypeConfig`.
pub(super) fn let_to_have<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let e = crate::inst(chk, e);
    if !has_dep_let(chk, e) {
        return Ok(e);
    }
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::All;
    let cfg = crate::defeq::infer_type_config(cfg);
    let saved = chk.zeta_track.replace(Default::default());
    let r = with_cfg(chk, cfg, |chk| {
        let mut m = M {
            count: 0,
            results: FxHashMap::default(),
            let_fvars: Vec::new(),
        };
        visit(chk, &mut m, e).map(|r| r.expr)
    });
    chk.zeta_track = saved;
    r
}
