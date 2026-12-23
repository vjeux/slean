//! `getFunInfoNArgs` (Lean v4.36.0's `src/Lean/Meta/FunInfo.lean`; Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0) on the checker: what `isDefEqArgs` reads of each parameter.

use crate::Checker;
use crate::R;
use crate::ctx::UnkeyedReads;
use crate::facts::{Answer, FactKey, Meter, Unkeyed};
use crate::synth::{enter_binders, scoped};
use crate::{ArenaCtx, Transparency};
use slean_kernel::walk;
use slean_term::{BinderInfo, ExprId, ExprView, LevelView, Terms as _, TermsMut as _};

/// The part of Meta's `ParamInfo` definitional equality reads.
#[derive(Clone, Copy, Debug, PartialEq)]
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

/// Meta's `FunInfo` (`getFunInfoAux`): what its cache files when `full`, else what definitional
/// equality reads of each parameter alone.
#[derive(Debug, PartialEq)]
pub struct FunInfo {
    /// One per parameter.
    pub params: Vec<FullParamInfo>,
    /// `resultDeps`
    pub result_deps: Vec<u32>,
    /// Whether every field was worked out.
    pub full: bool,
}

/// Meta's whole `ParamInfo`.
#[derive(Debug, PartialEq)]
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

/// What definitional equality reads of `getFunInfoNArgs f n`, `getFunInfo f` for `n` = `usize::MAX`.
pub(crate) fn fun_info<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<std::rc::Rc<FunInfo>> {
    check_cache(chk, f, n, false)
}

/// Meta's whole `getFunInfoNArgs f n` (`getFunInfo f` for `n` = `usize::MAX`).
pub(crate) fn full_fun_info<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> R<std::rc::Rc<FunInfo>> {
    check_cache(chk, f, n, true)
}

/// `getFunInfoAux f n`'s analysis, which `checkFunInfoCache` runs where Meta's cache and the
/// environment's realizations have no answer: every field, its telescopes with the generator's names.
pub fn analyze<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, n: usize) -> R<FunInfo> {
    crate::lean_miss(chk, |chk| fun_info_at(chk, f, n, true))
}

/// `checkFunInfoCache f n`: what is known for the configuration ([`crate::Facts`]);
/// else `realizeValue`'s, for a constant whose information it works out ([`realized`]); else
/// worked out here. Where the engine follows Meta's caches ([`ArenaCtx::follows_lean_fun_info`])
/// and Meta's lacks it, the telescopes take the generator's names as Meta's do, and the answer is
/// filed for Meta's cache; `realizeValue`'s take none. An answer whose computation read what no key
/// holds ([`UnkeyedReads`]) is Meta's cache's to give (spec 027 FR43).
fn check_cache<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
    full: bool,
) -> R<std::rc::Rc<FunInfo>> {
    let own = f;
    if chk.ctx.follows_lean_fun_info() && chk.ctx.mctx().silent == 0 && realized(chk, f).is_none() {
        let key = FactKey::typing(chk, f);
        if let Some(k) = chk.facts.metas_fun_info(key, n as u32) {
            chk.take_again(k.took, false, false)?;
            return Ok(k.value);
        }
        if let Some(info) = metas_info(chk, f, n) {
            return Ok(info);
        }
        let m = chk.meter();
        let info = std::rc::Rc::new(analyze(chk, f, n)?);
        let metas = C::lean_fun_info_insert(chk, f, n, &info);
        keep(chk, &m, f, n, &info, metas);
        return Ok(info);
    }
    let f = level_generic(chk, f);
    let key = FactKey::typing(chk, f);
    if let Some(k) = chk.facts.find_fun_info(key, n as u32)
        && (k.value.full || !full)
    {
        chk.take_again(k.took, false, false)?;
        let full = k.value.full;
        chk.recheck_fun_info(key, n as u32, |chk| check_cache(chk, f, n, full));
        return Ok(k.value);
    }
    let m = chk.meter();
    crate::trace(|| format!("  funInfo {} {n}", chk.pp(f)));
    if let Some(c) = realized(chk, f) {
        let info = crate::silently(chk, |chk| {
            C::realize_fun_info(chk, c, (f, n as u32), full, |chk| {
                fun_info_at(chk, f, n, full)
            })
        })?;
        keep(chk, &m, f, n, &info, false);
        return Ok(info);
    }
    if let Some(info) = metas_info(chk, own, n) {
        if f != own {
            let answer = Answer::of_metas_cache(info.clone());
            chk.facts.keep_fun_info(key, n as u32, answer, false);
        }
        return Ok(info);
    }
    let info =
        chk.noting_depth(|chk| crate::silently(chk, |chk| fun_info_at(chk, own, n, true)))?;
    let info = std::rc::Rc::new(info);
    let metas = C::lean_fun_info_insert(chk, own, n, &info);
    keep(chk, &m, own, n, &info, metas);
    if f != own {
        keep(chk, &m, f, n, &info, false);
    }
    Ok(info)
}

/// Meta's cache's information about `f` with `n` arguments, known from here on.
fn metas_info<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
) -> Option<std::rc::Rc<FunInfo>> {
    let info = C::lean_fun_info_cached(chk, f, n)?;
    chk.ctx.note_unkeyed(UnkeyedReads::ANY);
    let key = FactKey::typing(chk, f);
    let answer = Answer::of_metas_cache(info.clone());
    chk.facts.keep_fun_info(key, n as u32, answer, true);
    Some(info)
}

/// Keeps `info` as `getFunInfoNArgs f n`, found since `m`; `metas`: Meta's cache has it too.
fn keep<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    m: &Meter,
    f: ExprId,
    n: usize,
    info: &std::rc::Rc<FunInfo>,
    metas: bool,
) {
    let answer = chk.answer(m, info.clone(), 0, 0, Unkeyed::All);
    let key = FactKey::typing(chk, f);
    chk.facts.keep_fun_info(key, n as u32, answer, metas);
}

/// The constant `f` when `checkFunInfoCache` has `realizeValue` compute its information: one
/// without universe metavariables whose realizations are enabled. `realizeValue` runs the
/// computation in a fresh `Meta.Context` on the constant's own environment and options, whatever
/// the caller's, and every caller reads its answer ([`ArenaCtx::realize_fun_info`]).
fn realized<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId) -> Option<slean_term::NameId> {
    match chk.st.expr_view(f) {
        ExprView::Const(c, _) if !chk.st.expr(f).has_level_mvar() => {
            C::realizes_values(chk, c).then_some(c)
        }
        _ => None,
    }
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

/// `getFunInfoAux`'s computation, under `withAtLeastTransparency .default`.
fn fun_info_at<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
    full: bool,
) -> R<FunInfo> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = cfg.transparency.max(Transparency::Default);
    C::with_config(chk, cfg, |chk| fun_info_params(chk, f, n, full))
}

/// The telescope (`forallBoundedTelescope fnType n`), then per parameter `isClass?` and `isProp`;
/// `full`, Meta's own computation: its telescopes take the generator's names (`mkFreshFVarId`),
/// and the rest of Meta's `FunInfo` is worked out too (`isDecInst`'s `forallTelescopeReducing`,
/// the dependencies).
fn fun_info_params<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
    full: bool,
) -> R<FunInfo> {
    let mut ty = crate::infer::infer_type(chk, f)?;
    if full {
        // Meta's `forallBoundedTelescope fnType n`, its names and local instances' `isClass?`.
        return crate::assign::forall_bounded_telescope(chk, ty, n, |chk, xs, body| {
            let params = xs.iter().map(|&x| {
                let d = chk.local_decl(x).expect("a telescope's variable");
                (d.ty, d.bi)
            });
            let params: Vec<_> = params.collect();
            fun_info_under(chk, xs, &params, body, true)
        });
    }
    scoped(chk, |chk| {
        let mut fvars: Vec<ExprId> = Vec::new();
        let mut params: Vec<(ExprId, BinderInfo)> = Vec::new();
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
            enter_binders(chk, &[x]);
            fvars.push(x);
            params.push((dom, bi));
            ty = body;
        }
        fun_info_under(chk, &fvars, &params, ty, false)
    })
}

/// [`fun_info_params`] under the telescope's variables `fvars`, their types and binders `params`,
/// its body `ty`.
fn fun_info_under<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    fvars: &[ExprId],
    params: &[(ExprId, BinderInfo)],
    ty: ExprId,
    full: bool,
) -> R<FunInfo> {
    let decidable = full.then(|| {
        chk.st
            .mk_name_str(slean_term::NameId::ANONYMOUS, "Decidable")
    });
    let mut infos: Vec<FullParamInfo> = Vec::with_capacity(params.len());
    let mut ho: Vec<ExprId> = Vec::new();
    for &(dom, bi) in params {
        let dep_ho_out =
            !ho.is_empty() && walk::find(&chk.st, dom, |_, n| n.has_fvar(), |x| ho.contains(&x));
        let class = crate::synth::is_class(chk, dom)?;
        let is_instance = class.is_some() && bi != BinderInfo::Default;
        let back_deps = if full {
            collect_deps(chk, fvars, dom)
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
        collect_deps(chk, fvars, ty)
    } else {
        Vec::new()
    };
    update_has_fwd_deps(&mut infos, &result_deps);
    Ok(FunInfo {
        params: infos,
        result_deps,
        full,
    })
}

/// `collectDeps fvars e`: the positions of the variables of `fvars` that `e` mentions, in order.
///
/// Lean 4.36.0 walks `e` as a tree, which takes a time exponential in how deep its shared parts nest
/// (a type with a chain of `letI`, lean4#16928; its next releases walk each part once, lean4#17021).
/// This walks each part once, with the same answer.
fn collect_deps<C: ArenaCtx>(chk: &Checker<'_, C>, fvars: &[ExprId], e: ExprId) -> Vec<u32> {
    let mentioned = walk::fvars(&chk.st, e);
    let position = |x: &ExprId| fvars.iter().position(|v| v == x).map(|i| i as u32);
    let mut deps: Vec<u32> = mentioned.iter().filter_map(position).collect();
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
