//! `checkMotive?` (Lean v4.37.0's `src/Lean/Meta/Tactic/Rewrite.lean`; Copyright (c) 2020 Microsoft Corporation,
//! Apache 2.0): a rewrite's motive `fun _a => eAbst` checked where `_a` occurs only, as the rest is the target's own.

use crate::defeq::{is_def_eq, restore_state, save_state};
use crate::infer::infer_type;
use crate::synth::SynthHost;
use crate::{ArenaCtx, Checker, FxHashMap, Transparency};
use slean_kernel::R;
use slean_term::{BinderInfo, ExprId, ExprView, NameId, Terms as _, TermsMut as _};

/// The subterms visited, each at `_a`'s variable.
type Seen = FxHashMap<ExprId, ExprId>;

/// `checkMotive? α eAbst`: whether `fun _a : alpha => e_abst` is type correct, given that the subterms of `e_abst`
/// without loose bound variables are. `false`, and the state as it was, where the check fails or cannot say (a
/// binder whose type or value contains `_a`).
pub(super) fn check_motive<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    alpha: ExprId,
    e_abst: ExprId,
) -> R<bool> {
    let saved = save_state(chk);
    let postponed = chk.ctx.mctx().engine_postponed().to_vec();
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::All;
    let n = C::static_name(chk, "_a");
    let r = C::with_config(chk, cfg, |chk| {
        with_binder(chk, n, alpha, BinderInfo::Default, None, |chk, a| {
            visit(chk, a, e_abst, &mut Seen::default())
        })
    });
    match r {
        Ok(Some(_)) => Ok(true),
        Err(e) if !crate::caught(chk, &e) => Err(e),
        // `catch _ => s.restore; return false`
        _ => {
            restore_state(chk, saved);
            chk.ctx.mctx_mut().set_postponed(postponed);
            Ok(false)
        }
    }
}

/// `withLocalDecl n bi ty k`, or `withLetDecl n ty value k` (a `have`'s under `nondep`).
fn with_binder<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    ty: ExprId,
    bi: BinderInfo,
    value: Option<(ExprId, bool)>,
    k: impl FnOnce(&mut Checker<'_, C>, ExprId) -> R<T>,
) -> R<T> {
    if chk.ctx.follows_lean_caches() {
        chk.ctx.mctx_mut().skip_name();
    }
    let x = match value {
        Some((v, nondep)) => chk.mk_let_or_have_decl(n, ty, v, nondep),
        None => chk.mk_local_decl(n, ty, bi),
    };
    let open = chk.ctx.mctx().open_locals.len();
    if let Some(c) = crate::assign::lctx_code(chk, x) {
        chk.ctx.mctx_mut().open_locals.push(c);
    }
    let insts = C::local_instances(chk).len();
    let r = crate::synth::with_new_local_instances(chk, &[x], 0).and_then(|_| k(chk, x));
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

fn is_open<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    chk.st.expr(e).loose_bvar_range() > 0
}

/// `visit e`: `e.instantiate1 a`, checked (`_a` is the only loose bound variable of `e`); none where Lean throws.
fn visit<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    a: ExprId,
    e: ExprId,
    seen: &mut Seen,
) -> R<Option<ExprId>> {
    if !is_open(chk, e) {
        return Ok(Some(e));
    }
    if let Some(&r) = seen.get(&e) {
        return Ok(Some(r));
    }
    let r = match chk.st.expr_view(e) {
        ExprView::BVar(_) => a,
        ExprView::App(..) => {
            let (f, args) = crate::app_spine_small(&chk.st, e);
            match visit_app(chk, a, f, &args, seen)? {
                Some(r) => r,
                None => return Ok(None),
            }
        }
        ExprView::MData(d, x) => {
            let Some(x) = visit(chk, a, x, seen)? else {
                return Ok(None);
            };
            chk.st.mk_mdata(d, x)
        }
        ExprView::Proj(s, i, x) => {
            let Some(x) = visit(chk, a, x, seen)? else {
                return Ok(None);
            };
            let p = chk.st.mk_proj(s, i, x);
            if !crate::check::check_proj(chk, p, x)? {
                return Ok(None);
            }
            p
        }
        ExprView::Lam(..) | ExprView::Pi(..) | ExprView::Let(..) => {
            if !visit_binders(chk, a, &mut Vec::new(), false, e, seen)? {
                return Ok(None);
            }
            slean_kernel::expr::instantiate1(&mut chk.st, e, a)
        }
        _ => return Ok(None),
    };
    seen.insert(e, r);
    Ok(Some(r))
}

/// `visit (f args)`: the arguments are checked from the first that changes on. `f_type` is then the type of the
/// function at `out[..j]`, with loose bound variables for `out[j..]`.
fn visit_app<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    a: ExprId,
    f: ExprId,
    args: &[ExprId],
    seen: &mut Seen,
) -> R<Option<ExprId>> {
    let Some(f2) = visit(chk, a, f, seen)? else {
        return Ok(None);
    };
    let mut out: Vec<ExprId> = Vec::with_capacity(args.len());
    let mut f_type = if is_open(chk, f) {
        Some(infer_type(chk, f2)?)
    } else {
        None
    };
    let mut j = 0;
    for &arg in args {
        let Some(arg2) = visit(chk, a, arg, seen)? else {
            return Ok(None);
        };
        let i = out.len();
        if f_type.is_none() && is_open(chk, arg) {
            let applied = chk.st.mk_apps(f2, &out);
            f_type = Some(infer_type(chk, applied)?);
            j = i;
        }
        if let Some(mut ty) = f_type {
            if !matches!(chk.st.expr_view(ty), ExprView::Pi(..)) {
                let t = chk.instantiate_rev(ty, &out[j..i]);
                ty = chk.whnf(t)?;
                j = i;
            }
            let ExprView::Pi(_, d, b, _) = chk.st.expr_view(ty) else {
                return Ok(None);
            };
            let d = chk.instantiate_rev(d, &out[j..i]);
            let arg_ty = infer_type(chk, arg2)?;
            if !is_def_eq(chk, d, arg_ty)? {
                return Ok(None);
            }
            f_type = Some(b);
        }
        out.push(arg2);
    }
    Ok(Some(chk.st.mk_apps(f2, &out)))
}

/// `visitBinders xs isType e`: the binders `e` begins with, whose loose bound variables are `xs` and `_a`: each type
/// and value instantiated by itself, the body once.
fn visit_binders<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    a: ExprId,
    xs: &mut Vec<ExprId>,
    is_type: bool,
    e: ExprId,
    seen: &mut Seen,
) -> R<bool> {
    let (n, ty, value, body, bi, is_type) = match chk.st.expr_view(e) {
        ExprView::Lam(n, d, b, bi) => (n, d, None, b, bi, is_type),
        ExprView::Pi(n, d, b, bi) => (n, d, None, b, bi, true),
        ExprView::Let(n, t, v, b, nondep) => {
            let v = chk.instantiate_rev(v, xs);
            (n, t, Some((v, nondep)), b, BinderInfo::Default, is_type)
        }
        _ => {
            let e = chk.instantiate_rev(e, xs);
            let Some(b) = visit(chk, a, e, seen)? else {
                return Ok(false);
            };
            if !is_type {
                return Ok(true);
            }
            let t = infer_type(chk, b)?;
            let t = chk.whnf(t)?;
            return Ok(matches!(chk.st.expr_view(t), ExprView::Sort(_)));
        }
    };
    let ty = chk.instantiate_rev(ty, xs);
    // A binder whose type or value contains `_a` is `check`'s.
    if is_open(chk, ty) || value.is_some_and(|(v, _)| is_open(chk, v)) {
        return Ok(false);
    }
    with_binder(chk, n, ty, bi, value, |chk, x| {
        xs.push(x);
        let r = visit_binders(chk, a, xs, is_type, body, seen);
        xs.pop();
        r
    })
}
