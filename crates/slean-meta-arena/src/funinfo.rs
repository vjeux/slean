//! `getFunInfoNArgs` (Lean v4.36.0's `src/Lean/Meta/FunInfo.lean`; Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0) on the checker: what `isDefEqArgs` reads of each parameter.

use crate::{ArenaCtx, Transparency};
use slean_kernel::{Checker, R};
use slean_term::{BinderInfo, ExprId, ExprView, Terms as _};

/// The part of Meta's `ParamInfo` definitional equality reads.
#[derive(Clone, Copy, Debug)]
pub struct ParamInfo {
    /// `binderInfo`
    pub bi: BinderInfo,
    /// `isProp`
    pub is_prop: bool,
    /// `isInstance`
    pub is_instance: bool,
    /// `higherOrderOutParam`
    pub ho_out: bool,
    /// `dependsOnHigherOrderOutParam`
    pub dep_ho_out: bool,
}

/// A `getFunInfoNArgs` question: the transparency, the function and the number of arguments.
pub type FunInfoKey = (Transparency, ExprId, u32);

/// `isProp ty`: `ty`'s type is `Prop`.
pub(crate) fn is_prop_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<bool> {
    crate::infer::is_prop(chk, ty)
}

/// `whnfD e`: `whnf` at default transparency.
pub(crate) fn default_whnf<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let mut cfg = chk.ctx.config();
    if cfg.transparency == Transparency::Default {
        return chk.whnf(e);
    }
    cfg.transparency = Transparency::Default;
    C::with_config(chk, cfg, |chk| chk.whnf(e))
}

/// `getFunInfoNArgs f n`: one entry per parameter of `f`'s type up to `n` (fewer when the type
/// has fewer binders after `whnf`). Meta's cache (`checkFunInfoCache`, keyed by the transparency,
/// `f` and `n`) decides whether the telescope runs and takes fresh names: a key Meta holds
/// ([`ArenaCtx::fun_info_cached`]) or this question computed takes none.
pub(crate) fn fun_info<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<std::rc::Rc<[ParamInfo]>> {
    let mut cfg = chk.ctx.config();
    let key = (cfg.transparency, f, n as u32);
    let mint =
        !chk.ctx.mctx().fun_info_done.contains(&key) && !C::fun_info_cached(chk, f, Some(n as u32));
    crate::trace(|| format!("  funInfo {} {n} mint {mint}", chk.pp(f)));
    // A closed function's answer an earlier question computed, where Meta answers from its
    // cache (where it computes, the names its computation takes depend on its other caches: the
    // computation runs).
    let closed = !chk.st.expr(f).has_fvar() && !chk.st.expr(f).has_mvar();
    if closed
        && !mint
        && let Some(infos) = C::fun_info_memo(chk, key)
    {
        return Ok(infos);
    }
    if cfg.transparency < Transparency::Default {
        cfg.transparency = Transparency::Default;
    }
    // A computation Meta answers from its cache takes no names: it runs quietly and gives back
    // the names it took.
    let (idx, fresh) = (chk.ctx.mctx().ngen.idx, chk.ctx.mctx().fresh_names);
    if !mint {
        chk.ctx.mctx_mut().quiet += 1;
    }
    let r = C::with_config(chk, cfg, |chk| fun_info_at(chk, f, n));
    if !mint {
        let m = chk.ctx.mctx_mut();
        m.quiet -= 1;
        m.ngen.idx = idx;
        m.fresh_names = fresh;
    }
    let infos: std::rc::Rc<[ParamInfo]> = r?.into();
    if closed {
        C::fun_info_memo_insert(chk, key, infos.clone());
    }
    if chk.ctx.mctx().quiet == 0 {
        chk.ctx.mctx_mut().fun_info_done.insert(key);
    }
    Ok(infos)
}

/// `getFunInfoAux`: the telescope (`forallBoundedTelescope fnType n`, a fresh variable per
/// binder), then per parameter `isClass?`, `isProp` and `isDecInst` (a `forallTelescopeReducing`
/// of its type), in Lean's order: the names they take are Meta's.
fn fun_info_at<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, n: usize) -> R<Vec<ParamInfo>> {
    let mut ty = crate::infer::infer_type(chk, f)?;
    let mut fvars: Vec<ExprId> = Vec::new();
    let mut params: Vec<(ExprId, BinderInfo)> = Vec::new();
    // `withNewLocalInstancesImp fvars j` runs on the variables opened since `j` before each
    // `whnf` of the rest and at the end (`isClass?` on their types: the names it takes).
    let mut j = 0;
    while fvars.len() < n {
        if !matches!(chk.st.expr_view(ty), ExprView::Pi(..)) {
            crate::synth::with_new_local_instances(chk, &fvars, j, None)?;
            j = fvars.len();
            let w = chk.whnf(ty)?;
            if !matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
                break;
            }
            ty = w;
        }
        let ExprView::Pi(name, dom, body, bi) = chk.st.expr_view(ty) else {
            unreachable!()
        };
        chk.ctx.mctx_mut().bump_fresh();
        let x = chk.mk_local_decl(name, dom, bi);
        fvars.push(x);
        params.push((dom, bi));
        ty = chk.instantiate_body(body, x);
    }
    crate::synth::with_new_local_instances(chk, &fvars, j, None)?;
    let mut infos: Vec<ParamInfo> = Vec::with_capacity(params.len());
    let mut ho: Vec<ExprId> = Vec::new();
    for &(dom, bi) in &params {
        let dep_ho_out = !ho.is_empty() && mentions_any(chk, dom, &ho);
        let class = crate::synth::is_class(chk, dom)?;
        let is_instance = class.is_some() && bi != BinderInfo::Default;
        let is_prop = is_prop_type(chk, dom)?;
        is_dec_inst_telescope(chk, dom)?;
        infos.push(ParamInfo {
            bi,
            is_prop,
            is_instance,
            ho_out: false,
            dep_ho_out,
        });
        if is_instance && let Some(c) = class {
            if let Some(pos) = C::out_param_positions(chk, c)
                && !pos.is_empty()
            {
                let mut args = Vec::new();
                chk.st.app_spine(dom, &mut args);
                for (i, &a) in args.iter().enumerate() {
                    if !pos.contains(&(i as u32)) {
                        continue;
                    }
                    if let Some(idx) = fvars.iter().position(|&v| v == a) {
                        let at = crate::infer::infer_type(chk, a)?;
                        let at = chk.whnf(at)?;
                        if matches!(chk.st.expr_view(at), ExprView::Pi(..)) {
                            infos[idx].ho_out = true;
                            if !ho.contains(&a) {
                                ho.push(a);
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(infos)
}

/// `isDecInst`'s `forallTelescopeReducing ty`: a fresh variable per binder of `ty` after `whnf`
/// (what definitional equality reads of the parameter does not depend on it; its names do).
fn is_dec_inst_telescope<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<()> {
    let mut t = ty;
    let mut xs: Vec<ExprId> = Vec::new();
    let mut j = 0;
    loop {
        if !matches!(chk.st.expr_view(t), ExprView::Pi(..)) {
            // `withNewLocalInstancesImp xs j`, then `whnf`.
            crate::synth::with_new_local_instances(chk, &xs, j, None)?;
            j = xs.len();
            t = chk.whnf(t)?;
        }
        let ExprView::Pi(name, dom, body, bi) = chk.st.expr_view(t) else {
            return Ok(());
        };
        chk.ctx.mctx_mut().bump_fresh();
        let x = chk.mk_local_decl(name, dom, bi);
        xs.push(x);
        t = chk.instantiate_body(body, x);
    }
}

/// Whether `e` mentions one of the free variables `xs`.
fn mentions_any<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, xs: &[ExprId]) -> bool {
    if !chk.st.expr(e).has_fvar() {
        return false;
    }
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() {
            continue;
        }
        if xs.contains(&x) {
            return true;
        }
        match chk.st.expr_view(x) {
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
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => stack.push(y),
            _ => {}
        }
    }
    false
}
