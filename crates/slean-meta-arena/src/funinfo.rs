//! `getFunInfoNArgs` (Lean v4.36.0's `src/Lean/Meta/FunInfo.lean`; Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0) on the checker: what `isDefEqArgs` reads of each parameter.

use crate::{ArenaCtx, Transparency, inst};
use slean_kernel::{Checker, R};
use slean_term::{BinderInfo, ExprId, ExprView, LevelView, NameId, Terms as _};

/// The part of Meta's `ParamInfo` definitional equality reads.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ParamInfo {
    pub bi: BinderInfo,
    pub is_prop: bool,
    pub is_instance: bool,
    pub ho_out: bool,
    pub dep_ho_out: bool,
}

/// `isProp ty`: `ty`'s type is `Prop`.
pub(crate) fn is_prop_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<bool> {
    let tt = crate::infer::infer_type(chk, ty)?;
    let tt = default_whnf(chk, tt)?;
    Ok(match chk.st.expr_view(tt) {
        ExprView::Sort(l) => {
            let l = crate::inst_level(chk, l);
            matches!(chk.st.level_view(l), LevelView::Zero)
        }
        _ => false,
    })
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

/// `isClass? ty` (`isClassQuick?`, then `isClassExpensive?` at reducible transparency).
pub(crate) fn is_class_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
) -> R<Option<NameId>> {
    let mut t = ty;
    for _ in 0..64 {
        // Under binders: the head of the body decides.
        loop {
            match chk.st.expr_view(t) {
                ExprView::Pi(_, _, b, _) => t = b,
                ExprView::MData(_, x) => t = x,
                _ => break,
            }
        }
        let t2 = inst(chk, t);
        let head = chk.st.app_head(t2);
        match chk.st.expr_view(head) {
            ExprView::Const(c, _) => {
                if C::is_class(chk, c) {
                    return Ok(Some(c));
                }
                // A definition may unfold to a class (`isClassExpensive?`: `whnfR`).
                let Some(info) = chk.find_or_load_const(c) else {
                    return Ok(None);
                };
                if !matches!(&*info, slean_term::decl::ConstantInfo::Defn(_)) {
                    return Ok(None);
                }
                if t2.has_loose_bvars(chk) {
                    return Ok(None);
                }
                let mut cfg = chk.ctx.config();
                cfg.transparency = Transparency::Reducible;
                let w = C::with_config(chk, cfg, |chk| chk.whnf(t2))?;
                if w == t2 {
                    return Ok(None);
                }
                t = w;
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}

trait LooseBVars {
    fn has_loose_bvars<C: ArenaCtx>(self, chk: &Checker<'_, C>) -> bool;
}

impl LooseBVars for ExprId {
    fn has_loose_bvars<C: ArenaCtx>(self, chk: &Checker<'_, C>) -> bool {
        chk.st.expr(self).loose_bvar_range() > 0
    }
}

/// `getFunInfoNArgs f n`: one entry per parameter of `f`'s type up to `n` (fewer when the type
/// has fewer binders after `whnf`). Meta's cache (`checkFunInfoCache`, keyed by the transparency,
/// `f` and `n`) decides whether the telescope runs and takes fresh names: a key Meta holds
/// ([`ArenaCtx::fun_info_cached`]) or this question computed takes none.
pub(crate) fn fun_info<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<Vec<ParamInfo>> {
    let mut cfg = chk.ctx.config();
    let key = (cfg.transparency, f, n as u32);
    let mint =
        !chk.ctx.mctx().fun_info_done.contains(&key) && !C::fun_info_cached(chk, f, Some(n as u32));
    if cfg.transparency < Transparency::Default {
        cfg.transparency = Transparency::Default;
    }
    let r = C::with_config(chk, cfg, |chk| fun_info_at(chk, f, n, mint))?;
    chk.ctx.mctx_mut().fun_info_done.insert(key);
    Ok(r)
}

fn fun_info_at<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
    mint: bool,
) -> R<Vec<ParamInfo>> {
    let mut ty = crate::infer::infer_type(chk, f)?;
    let mut fvars: Vec<ExprId> = Vec::new();
    let mut types: Vec<ExprId> = Vec::new();
    let mut infos: Vec<ParamInfo> = Vec::new();
    let mut ho: Vec<ExprId> = Vec::new();
    while fvars.len() < n {
        if !matches!(chk.st.expr_view(ty), ExprView::Pi(..)) {
            let w = chk.whnf(ty)?;
            if !matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
                break;
            }
            ty = w;
        }
        let ExprView::Pi(name, dom, body, bi) = chk.st.expr_view(ty) else {
            unreachable!()
        };
        // `forallBoundedTelescope` mints a fresh free variable per binder.
        if mint {
            chk.ctx.mctx_mut().bump_fresh();
        }
        let x = chk.mk_local_decl(name, dom, bi);
        let dep_ho_out = !ho.is_empty() && mentions_any(chk, dom, &ho);
        let class = is_class_type(chk, dom)?;
        let is_instance = class.is_some() && bi != BinderInfo::Default;
        let is_prop = is_prop_type(chk, dom)?;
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
        fvars.push(x);
        types.push(dom);
        ty = chk.instantiate_body(body, x);
    }
    Ok(infos)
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
