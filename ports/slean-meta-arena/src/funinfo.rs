//! `getFunInfoNArgs` (Lean v4.36.0's `src/Lean/Meta/FunInfo.lean`; Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0) on the checker: what `isDefEqArgs` reads of each parameter.

use crate::Checker;
use crate::{ArenaCtx, Transparency};
use slean_kernel::R;
use slean_term::{BinderInfo, ExprId, ExprView, LevelView, Terms as _, TermsMut as _};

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

/// Meta's whole `FunInfo` (`getFunInfoAux`), what its cache files.
#[derive(Debug)]
pub struct FullFunInfo {
    /// One per parameter.
    pub params: Vec<FullParamInfo>,
    /// `resultDeps`
    pub result_deps: Vec<u32>,
}

/// Meta's whole `ParamInfo`.
#[derive(Debug)]
pub struct FullParamInfo {
    /// What definitional equality reads.
    pub info: ParamInfo,
    /// `hasFwdDeps`
    pub has_fwd_deps: bool,
    /// `backDeps`
    pub back_deps: Vec<u32>,
    /// `isDecInst`
    pub is_dec_inst: bool,
}

/// `getFunInfoNArgs f n`, `getFunInfo f` for `n` = `usize::MAX` (`checkFunInfoCache`): where
/// the engine follows Meta's caches
/// ([`ArenaCtx::follows_lean_fun_info`]), Meta computes `f`'s information in the question's context
/// on a miss of its own cache, its telescopes taking the generator's names, unless `f` is a
/// constant without universe metavariables, whose information `realizeValue` computes elsewhere:
/// the engine computes it there in full, files it for Meta's cache, and takes the same names.
pub(crate) fn fun_info<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<std::rc::Rc<[ParamInfo]>> {
    if realized(chk, f) {
        if let Some(infos) = chk
            .ctx
            .mctx()
            .fun_info_done
            .get(&(Transparency::Default, f, n as u32))
        {
            return Ok(infos.clone());
        }
        return C::with_realize_value_ctx(chk, |chk| fun_info_here(chk, f, n));
    }
    fun_info_here(chk, f, n)
}

/// Whether `checkFunInfoCache` has `realizeValue` compute `f`'s information: a constant without
/// universe metavariables whose realizations are enabled. `realizeValue` runs the computation in
/// a fresh `Meta.Context` ([`ArenaCtx::with_realize_value_ctx`]), whatever the caller's
/// transparency or `canUnfold` predicate (`withCanUnfoldPred`), and every caller reads its answer.
fn realized<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId) -> bool {
    match chk.st.expr_view(f) {
        ExprView::Const(c, _) => !chk.st.expr(f).has_level_mvar() && C::realizes_values(chk, c),
        _ => false,
    }
}

/// [`fun_info`] in the context its answer is worked out in.
fn fun_info_here<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<std::rc::Rc<[ParamInfo]>> {
    if !chk.ctx.follows_lean_fun_info() || chk.ctx.mctx().silent > 0 {
        // Worked out without names: the engine's memo keeps it from question to question, and
        // the names a question takes must not depend on what the memo kept (spec 001 DEC-9).
        return silently(chk, |chk| engine_fun_info(chk, f, n));
    }
    let lkey = (chk.ctx.config().lean_key(), f, n as u32);
    if !realized(chk, f)
        && !chk.ctx.mctx().lean_fun_info_seen.contains(&lkey)
        && !C::lean_fun_info_cached(chk, f, n)
    {
        let mut cfg = chk.ctx.config();
        let key = (cfg.transparency, f, n as u32);
        if cfg.transparency < Transparency::Default {
            cfg.transparency = Transparency::Default;
        }
        let full = crate::lean_miss(chk, |chk| {
            C::with_config(chk, cfg, |chk| fun_info_at(chk, f, n, true))
        })?;
        chk.ctx.mctx_mut().lean_fun_info_seen.insert(lkey);
        C::lean_fun_info_insert(chk, f, n, &full);
        let infos: std::rc::Rc<[ParamInfo]> = full.params.iter().map(|p| p.info).collect();
        chk.ctx.mctx_mut().fun_info_done.insert(key, infos.clone());
        return Ok(infos);
    }
    // What Meta's cache (or `realizeValue`) holds: worked out without names.
    silently(chk, |chk| engine_fun_info(chk, f, n))
}

/// Runs `k` for an answer Meta's caches (or `realizeValue`'s) already hold: it takes none of the
/// generator's names and counts no unfolding under `diagnostics`.
fn silently<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    chk.ctx.mctx_mut().silent += 1;
    let unfolds = chk.unfolds.take();
    let r = k(chk);
    chk.unfolds = unfolds;
    chk.ctx.mctx_mut().silent -= 1;
    r
}

/// Meta's whole `FunInfo` for `getFunInfoNArgs f n` (`getFunInfo f` for `n` = `usize::MAX`), as
/// [`fun_info`] takes names: where Meta's cache misses. Kept for the question.
pub(crate) fn full_fun_info<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<std::rc::Rc<FullFunInfo>> {
    if realized(chk, f) {
        if let Some(full) =
            chk.ctx
                .mctx()
                .full_fun_info_done
                .get(&(Transparency::Default, f, n as u32))
        {
            return Ok(full.clone());
        }
        return C::with_realize_value_ctx(chk, |chk| full_fun_info_here(chk, f, n));
    }
    full_fun_info_here(chk, f, n)
}

/// [`full_fun_info`] in the context its answer is worked out in.
fn full_fun_info_here<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<std::rc::Rc<FullFunInfo>> {
    let mut cfg = chk.ctx.config();
    let key = (cfg.transparency, f, n as u32);
    let names = chk.ctx.follows_lean_fun_info() && chk.ctx.mctx().silent == 0 && {
        let lkey = (chk.ctx.config().lean_key(), f, n as u32);
        !realized(chk, f)
            && !chk.ctx.mctx().lean_fun_info_seen.contains(&lkey)
            && !C::lean_fun_info_cached(chk, f, n)
    };
    if !names && let Some(full) = chk.ctx.mctx().full_fun_info_done.get(&key) {
        return Ok(full.clone());
    }
    if cfg.transparency < Transparency::Default {
        cfg.transparency = Transparency::Default;
    }
    if names {
        let lkey = (chk.ctx.config().lean_key(), f, n as u32);
        let full = crate::lean_miss(chk, |chk| {
            C::with_config(chk, cfg, |chk| fun_info_at(chk, f, n, true))
        })?;
        chk.ctx.mctx_mut().lean_fun_info_seen.insert(lkey);
        C::lean_fun_info_insert(chk, f, n, &full);
        let infos: std::rc::Rc<[ParamInfo]> = full.params.iter().map(|p| p.info).collect();
        chk.ctx.mctx_mut().fun_info_done.insert(key, infos);
        let full = std::rc::Rc::new(full);
        chk.ctx
            .mctx_mut()
            .full_fun_info_done
            .insert(key, full.clone());
        return Ok(full);
    }
    let full = silently(chk, |chk| {
        C::with_config(chk, cfg, |chk| fun_info_at(chk, f, n, true))
    });
    let full = std::rc::Rc::new(full?);
    chk.ctx
        .mctx_mut()
        .full_fun_info_done
        .insert(key, full.clone());
    Ok(full)
}

/// `getFunInfoNArgs f n` from the engine's own caches: one entry per parameter of `f`'s type up
/// to `n` (fewer when the type has fewer binders after `whnf`), cached by the transparency, `f`
/// and `n` for the question and, for a closed function, for the session
/// ([`ArenaCtx::fun_info_memo`]).
fn engine_fun_info<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<std::rc::Rc<[ParamInfo]>> {
    let f = level_generic(chk, f);
    let mut cfg = chk.ctx.config();
    let key = (cfg.transparency, f, n as u32);
    if let Some(infos) = chk.ctx.mctx().fun_info_done.get(&key) {
        return Ok(infos.clone());
    }
    crate::trace(|| format!("  funInfo {} {n}", chk.pp(f)));
    let closed = !chk.st.expr(f).has_fvar() && !chk.st.expr(f).has_mvar();
    if closed && let Some(infos) = C::fun_info_memo(chk, key) {
        chk.ctx.mctx_mut().fun_info_done.insert(key, infos.clone());
        return Ok(infos);
    }
    if cfg.transparency < Transparency::Default {
        cfg.transparency = Transparency::Default;
    }
    let infos: std::rc::Rc<[ParamInfo]> =
        C::with_config(chk, cfg, |chk| fun_info_at(chk, f, n, false))?
            .params
            .into_iter()
            .map(|p| p.info)
            .collect();
    if closed {
        C::fun_info_memo_insert(chk, key, infos.clone());
    }
    chk.ctx.mctx_mut().fun_info_done.insert(key, infos.clone());
    Ok(infos)
}

/// `f` with its universe metavariables as the constant's own parameters, when it is a constant
/// whose levels are all unassigned universe metavariables (a resolution's candidate, each
/// instantiated with fresh ones): its information reads its type's binders, which such levels do
/// not change (a metavariable, like a parameter, makes no binder's type a proposition: neither is
/// `0`), so it is the parametric constant's, and one entry serves every instantiation.
fn level_generic<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId) -> ExprId {
    let ExprView::Const(c, ls) = chk.st.expr_view(f) else {
        return f;
    };
    if !chk.st.expr(f).has_level_mvar() {
        return f;
    }
    let lv = chk.st.levels(ls).to_vec();
    let unassigned = |chk: &Checker<'_, C>, l| {
        matches!(chk.st.level_view(l), LevelView::MVar(_))
            && chk.ctx.mctx().level_value(l).is_none()
    };
    if !lv.iter().all(|&l| unassigned(chk, l)) {
        return f;
    }
    let Some(ps) = chk
        .find_or_load_const(c)
        .map(|ci| ci.cval().level_params.clone())
    else {
        return f;
    };
    if ps.len() != lv.len() {
        return f;
    }
    let params: Vec<_> = ps
        .iter()
        .map(|&p| chk.st.intern_level(LevelView::Param(p)))
        .collect();
    let ls = chk.st.intern_levels(&params);
    chk.st.mk_const(c, ls)
}

/// `getFunInfoAux`: the telescope (`forallBoundedTelescope fnType n`), then per parameter
/// `isClass?` and `isProp`; `full`, Meta's own computation: its telescopes take the generator's
/// names (`mkFreshFVarId`), and the rest of Meta's `FunInfo` is worked out too (`isDecInst`'s
/// `forallTelescopeReducing`, the dependencies).
fn fun_info_at<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
    full: bool,
) -> R<FullFunInfo> {
    let mut ty = crate::infer::infer_type(chk, f)?;
    let mut fvars: Vec<ExprId> = Vec::new();
    let mut params: Vec<(ExprId, BinderInfo)> = Vec::new();
    if full {
        // Meta's `forallBoundedTelescope fnType n`, its names and local instances' `isClass?`.
        let (xs, body) = crate::assign::forall_bounded_telescope_body(chk, ty, n)?;
        for &x in &xs {
            let d = chk.local_decl(x).expect("a telescope's variable");
            params.push((d.ty, d.bi));
        }
        fvars = xs;
        ty = body;
    } else {
        // As Meta's `forallTelescopeReducing` does: each binder's type instantiated with the
        // variables of the binders after the last reduction (`instantiateRevRange`), the body
        // only where it is reduced, so that n binders cost n binder types, not n bodies.
        let mut k = 0;
        while fvars.len() < n {
            if !matches!(chk.st.expr_view(ty), ExprView::Pi(..)) {
                let t = chk.instantiate_rev(ty, &fvars[k..]);
                let w = chk.whnf(t)?;
                if !matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
                    break;
                }
                ty = w;
                k = fvars.len();
            }
            let ExprView::Pi(name, dom, body, bi) = chk.st.expr_view(ty) else {
                unreachable!()
            };
            let dom = chk.instantiate_rev(dom, &fvars[k..]);
            let x = chk.mk_local_decl(name, dom, bi);
            fvars.push(x);
            params.push((dom, bi));
            ty = body;
        }
    }
    let decidable = full.then(|| {
        chk.st
            .mk_name_str(slean_term::NameId::ANONYMOUS, "Decidable")
    });
    let mut infos: Vec<FullParamInfo> = Vec::with_capacity(params.len());
    let mut ho: Vec<ExprId> = Vec::new();
    for &(dom, bi) in &params {
        let dep_ho_out = !ho.is_empty() && mentions_any(chk, dom, &ho);
        let class = crate::synth::is_class(chk, dom)?;
        let is_instance = class.is_some() && bi != BinderInfo::Default;
        let back_deps = if full {
            collect_deps(chk, &fvars, dom)
        } else {
            Vec::new()
        };
        update_has_fwd_deps(&mut infos, &back_deps);
        let is_prop = is_prop_type(chk, dom)?;
        // `forallTelescopeReducing decl.type fun _ type => return type.isAppOf ``Decidable`.
        let is_dec_inst = match decidable {
            Some(d) => crate::synth::telescope_reducing(chk, dom, false, |chk, _, body| {
                let h = chk.st.app_head(body);
                Ok(matches!(chk.st.expr_view(h), ExprView::Const(c, _) if c == d))
            })?,
            None => false,
        };
        infos.push(FullParamInfo {
            info: ParamInfo {
                bi,
                is_prop,
                is_instance,
                ho_out: false,
                dep_ho_out,
            },
            has_fwd_deps: false,
            back_deps,
            is_dec_inst,
        });
        if is_instance && let Some(c) = class {
            if let Some(pos) = C::out_param_positions(chk, c)
                && !pos.is_empty()
            {
                let (_, args) = crate::app_spine_small(&chk.st, dom);
                for (i, &a) in args.iter().enumerate() {
                    if !pos.contains(&(i as u32)) {
                        continue;
                    }
                    if let Some(idx) = fvars.iter().position(|&v| v == a) {
                        let at = crate::infer::infer_type(chk, a)?;
                        let at = chk.whnf(at)?;
                        if matches!(chk.st.expr_view(at), ExprView::Pi(..)) {
                            infos[idx].info.ho_out = true;
                            if !ho.contains(&a) {
                                ho.push(a);
                            }
                        }
                    }
                }
            }
        }
    }
    let result_deps = if full {
        collect_deps(chk, &fvars, ty)
    } else {
        Vec::new()
    };
    update_has_fwd_deps(&mut infos, &result_deps);
    Ok(FullFunInfo {
        params: infos,
        result_deps,
    })
}

/// `collectDeps fvars e`: the positions of the variables of `fvars` that `e` mentions, in order.
fn collect_deps<C: ArenaCtx>(chk: &Checker<'_, C>, fvars: &[ExprId], e: ExprId) -> Vec<u32> {
    let mut deps: Vec<u32> = Vec::new();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(_) => {
                if let Some(i) = fvars.iter().position(|&v| v == x)
                    && !deps.contains(&(i as u32))
                {
                    deps.push(i as u32);
                }
            }
            ExprView::App(g, a) => {
                stack.push(a);
                stack.push(g);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                stack.push(b);
                stack.push(t);
            }
            ExprView::Let(_, t, v, b, _) => {
                stack.push(b);
                stack.push(v);
                stack.push(t);
            }
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => stack.push(y),
            _ => {}
        }
    }
    deps.sort_unstable();
    deps
}

/// `updateHasFwdDeps pinfo backDeps`
fn update_has_fwd_deps(infos: &mut [FullParamInfo], back_deps: &[u32]) {
    for &i in back_deps {
        if let Some(p) = infos.get_mut(i as usize) {
            p.has_fwd_deps = true;
        }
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
