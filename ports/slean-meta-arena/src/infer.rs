//! Meta's `inferType` on the checker (Lean v4.36.0 `src/Lean/Meta/InferType.lean`; Copyright
//! (c) 2019 Microsoft Corporation, Apache 2.0): the types Meta compares and assigns, which the
//! kernel's inference builds differently. How a type is worked out is in [`crate::typing`], for both forms of a term; here
//! are its configuration, the types that something is declared with, and what is kept: the engine's own cache in front of
//! Meta's.

use crate::ctx::{Effects, UnkeyedReads};
use crate::defeq::with_infer_type_config;
use crate::facts::{Answer, Asked, FactKey, Meter, Unkeyed};
use crate::{ArenaCtx, Checker, R, Throw};
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, ExprView, LevelId, NameId, Natural, Shape, Terms as _, TermsMut as _};

/// `inferType e` (`inferTypeImp`: a frame of Meta's recursion, under `withInferTypeConfig`: at least
/// `default` transparency, `all` staying `all`, with every reduction and structure eta on).
pub fn infer_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    chk.with_inc_rec_depth(|chk| with_infer_type_config(chk, |chk| infer(chk, e)))
}

/// `inferTypeImp.infer e`
pub(crate) fn infer<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    chk.ctx.called(crate::beats::INFER);
    match chk.st.expr_view(e) {
        ExprView::MData(_, x) => infer(chk, x),
        ExprView::App(..)
        | ExprView::Pi(..)
        | ExprView::Lam(..)
        | ExprView::Let(..)
        | ExprView::Proj(..) => check_cache(chk, e, |chk| crate::typing::infer(chk, e)),
        // `inferConstType c us`, Meta's cache asked only with levels.
        ExprView::Const(c, ls) if chk.st.levels(ls).is_empty() => infer_const_type(chk, e, c, ls),
        ExprView::Const(c, ls) => check_cache(chk, e, |chk| infer_const_type(chk, e, c, ls)),
        ExprView::BVar(_) => crate::error::throw(chk, Throw::LooseBVar(e)),
        // `inferFVarType`, `inferMVarType`: the declaration's type.
        ExprView::FVar(_) => Ok(fvar_decl(chk, e)?.ty),
        ExprView::MVar(_) => match chk.ctx.mvar_type(&mut chk.st, e) {
            Some(t) => Ok(t),
            None => crate::error::throw(chk, Throw::UnknownMVar(e)),
        },
        ExprView::Sort(u) => {
            let next = chk.st.mk_succ(u);
            Ok(chk.st.mk_sort(next))
        }
        ExprView::Nat(_) => Ok(chk.lit_type(true)),
        ExprView::Str(_) => Ok(chk.lit_type(false)),
    }
}

/// `FVarId.getDecl` for the free variable `x`: its declaration, else Lean's `unknown free variable`.
pub(crate) fn fvar_decl<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    x: ExprId,
) -> R<slean_kernel::error::LocalDecl> {
    C::declared_fvar(chk, x)?;
    match chk.local_decl(x) {
        Some(d) => Ok(d),
        None => crate::error::throw(chk, Throw::UnknownFVar(x)),
    }
}

/// `inferConstType c us`: `instantiateTypeLevelParams`, Meta's (its `max` and `imax` simplified,
/// `Level.instantiateParams`); `getConstInfo`'s unknown constant and the levels' count are Meta's
/// errors.
pub(crate) fn infer_const_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    c: NameId,
    ls: slean_term::LevelsId,
) -> R<ExprId> {
    chk.ctx.called(crate::beats::INFER_CONST);
    let Some(info) = chk.find_or_load_const(c) else {
        return crate::error::throw(chk, Throw::UnknownConstant(c));
    };
    let (ps, ty) = const_val(chk, c, &info);
    let us = chk.st.levels(ls).to_vec();
    if ps.len() != us.len() {
        return crate::error::throw(chk, Throw::IncorrectLevels(e));
    }
    Ok(chk.instantiate_level_params(ty, &ps, &us))
}

/// `getConstVal c`'s universe parameters and type: a theorem's are Meta's signature
/// ([`ArenaCtx::theorem_signature`]), the loaded declaration's otherwise.
pub(crate) fn const_val<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: NameId,
    info: &ConstantInfo,
) -> (Vec<NameId>, ExprId) {
    let sig = matches!(info, ConstantInfo::Thm(_)).then(|| C::theorem_signature(chk, c));
    sig.flatten()
        .unwrap_or_else(|| (info.cval().level_params.clone(), info.cval().ty))
}

/// `checkInferTypeCache e k`: the type of a term without metavariables, kept for the configuration
/// ([`crate::Facts`]).
fn check_cache<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<ExprId>,
) -> R<ExprId> {
    if chk.st.expr(e).has_mvar() {
        return k(chk);
    }
    check_cache_of(chk, e, k)
}

/// [`check_cache`] of a term without metavariables.
fn check_cache_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<ExprId>,
) -> R<ExprId> {
    chk.ctx.called(crate::beats::INFER_KEPT);
    // `cacheInferType := false`: Meta's cache is neither read nor filed, and every inference takes its names again.
    if !chk.ctx.cache_infer_type() {
        let key = FactKey::typing_anew(chk, e);
        if let Some(k) = chk.facts.find(Asked::Type, key) {
            chk.take_again(k.took, true, false)?;
            return Ok(k.value);
        }
        let m = chk.meter();
        let r = chk.noting_depth(k)?;
        if !chk.st.expr(r).has_mvar() && !chk.asked_for_instances(&m) {
            let answer = chk.answer(&m, r, chk.effects_since(&m).1, 0, Unkeyed::All);
            chk.facts.keep(Asked::Type, key, answer, false);
        }
        return Ok(r);
    }
    // A telescope's inference takes the generator's names (`mkFreshFVarId`), and `diagnostics`
    // counts what an inference unfolds, when Meta computes it, on a miss of Meta's cache
    // (`checkInferTypeCache`): a hit there takes none and counts nothing.
    if chk.ctx.mctx().silent == 0 && (chk.counts.is_some() || takes_names(chk, e)) {
        return meta_cache(chk, e, k);
    }
    engine_cache(chk, e, k)
}

/// Meta's `inferType` cache, followed: its entry for `e`, else the type worked out as Meta does on a
/// miss, taking names, and filed there. It's asked each time: it finds an entry by the objects that a term
/// is made of, too (`BudgetedCache`), so it can lose one that the engine knows.
fn meta_cache<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<ExprId>,
) -> R<ExprId> {
    if let Some(ty) = metas_type(chk, e) {
        chk.types_asked += 1;
        return Ok(ty);
    }
    let m = chk.meter();
    let keeps = |chk: &Checker<'_, C>, r: &ExprId| !chk.st.expr(*r).has_mvar();
    let r = chk.noting_depth(|chk| crate::lean_miss(chk, &[e], k, keeps))?;
    if keeps(chk, &r) {
        chk.types_asked += 1;
        let metas = C::lean_infer_insert(chk, e, r);
        keep_type(chk, &m, e, r, metas);
    }
    Ok(r)
}

/// The type of `e` that Meta's cache has, known from here on.
fn metas_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<ExprId> {
    let ty = C::lean_infer_cached(chk, e)?;
    chk.ctx.note_unkeyed(UnkeyedReads::ANY);
    let key = FactKey::typing(chk, e);
    let answer = Answer::of_metas_cache(ty);
    chk.facts.keep(Asked::Type, key, answer, true);
    Some(ty)
}

/// The type of `e`, if the engine knows it. (Meta keeps it too, so nothing is taken again.)
fn known_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    let key = FactKey::typing(chk, e);
    let Some(k) = chk.facts.find(Asked::Type, key) else {
        return Ok(None);
    };
    chk.take_again(k.took, false, false)?;
    chk.recheck(Asked::Type, key, |chk| infer_type(chk, e));
    Ok(Some(k.value))
}

/// Keeps the type `ty` of `e`, found since `m`; `metas`: Meta's cache has it too.
fn keep_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: &Meter, e: ExprId, ty: ExprId, metas: bool) {
    let answer = chk.answer(m, ty, Effects::default(), 0, Unkeyed::All);
    let key = FactKey::typing(chk, e);
    chk.facts.keep(Asked::Type, key, answer, metas);
    chk.kept_by_meta(m);
}

/// Whether Meta's inference of `e` opens a telescope (`inferForallType`, `inferLambdaType`, or an
/// application of a `fun` or `let`, `inferAppType`'s `inferType f`).
fn takes_names<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    let mut h = e;
    while let Shape::App(f, _) = chk.st.expr(h).shape() {
        h = f;
    }
    matches!(
        chk.st.expr(h).shape(),
        Shape::Pi(..) | Shape::Lam(..) | Shape::Let(..)
    )
}

/// `forallBoundedTelescope (← inferType aux) numAlts`'s variables (`reduceMatcher?`'s alternatives, named by the generator), `aux`
/// the matcher's `value`, which has the universe parameters `params`, at the levels `us`, as `at_levels` gives it, applied to `prefix`:
/// the telescope's own, outside any local context. Where nobody is to look at them (`all_made` is false) their names are taken, and no more if that's possible
/// ([`names_of_a_telescope`](crate::synth::names_of_a_telescope)).
pub(crate) fn matcher_alternatives<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    (value, params): (ExprId, &[NameId]),
    us: slean_term::LevelsId,
    at_levels: impl FnOnce(&mut Checker<'_, C>) -> ExprId,
    prefix: &[ExprId],
    num_alts: usize,
    all_made: bool,
) -> R<Alternatives> {
    let ty = if !params.is_empty() && at_new_levels(chk, value, us, prefix.len()) {
        // `inferType` of the application, which has a metavariable: `inferAppType`, and `Meta`'s cache has no place for it.
        let cfg = crate::defeq::infer_type_config(chk.ctx.config());
        chk.with_inc_rec_depth(|chk| {
            C::with_config(chk, cfg, |chk| {
                chk.ctx
                    .called(crate::beats::INFER + crate::beats::INFER_APP);
                let levels = chk.st.levels(us).to_vec();
                let ty = type_at_levels(chk, value, (params, &levels))?;
                crate::typing::applied(chk, value, ty, prefix)
            })
        })?
    } else {
        let value = at_levels(chk);
        let aux = chk.st.mk_apps(value, prefix);
        infer_type(chk, aux)?
    };
    if !all_made && let Some(first) = crate::synth::names_of_a_telescope(chk, ty, num_alts) {
        return Ok(Alternatives::Named {
            ty,
            first,
            num_alts,
        });
    }
    crate::assign::forall_bounded_telescope(chk, ty, num_alts, |_, xs, _| {
        Ok(Alternatives::Made(xs.to_vec()))
    })
}

/// The variables that [`matcher_alternatives`] opens.
pub(crate) enum Alternatives {
    Made(Vec<ExprId>),
    /// Their names are taken, from the number `first` on (`None`: no names are taken now), and they aren't made: so many as `num_alts`, the first binders of `ty`.
    Named {
        ty: ExprId,
        first: Option<Natural>,
        num_alts: usize,
    },
}

impl Alternatives {
    /// The variables, which are made now if they aren't yet.
    pub(crate) fn made<C: ArenaCtx>(self, chk: &mut Checker<'_, C>) -> Vec<ExprId> {
        let (mut ty, mut next, num_alts) = match self {
            Alternatives::Made(xs) => return xs,
            Alternatives::Named {
                ty,
                first,
                num_alts,
            } => (ty, first, num_alts),
        };
        let mut xs = Vec::with_capacity(num_alts);
        while xs.len() < num_alts
            && let ExprView::Pi(name, d, b, bi) = chk.st.expr_view(ty)
        {
            let d = chk.instantiate_rev(d, &xs);
            let x = chk.mk_local_decl(name, d, bi);
            if let Some(i) = &mut next {
                crate::note_fvar_name(chk, x, i.clone());
                *i = &*i + Natural::from(1u32);
            }
            xs.push(x);
            ty = b;
        }
        xs
    }
}

/// Whether the universe parameters of `value` get a metavariable each, without a value, no two the same, as a theorem's that `simp`
/// tries, where `value` is a `fun` of `n` arguments or more; and nobody sees the steps of an inference.
fn at_new_levels<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    value: ExprId,
    us: slean_term::LevelsId,
    n: usize,
) -> bool {
    let is_mvar = |&l: &LevelId| matches!(chk.st.level_view(l), slean_term::LevelView::MVar(_));
    if !chk.st.levels(us).iter().all(is_mvar) {
        return false;
    }
    let levels = chk.st.levels(us).to_vec();
    let has_none = |&l: &LevelId| {
        crate::ensure_level_mvar(chk, l);
        chk.ctx.mctx().level_value(l).is_none()
    };
    let twice = (1..levels.len()).any(|i| levels[..i].contains(&levels[i]));
    if levels.is_empty() || twice || !levels.iter().all(has_none) {
        return false;
    }
    let mut body = value;
    let mut takes = || match chk.st.expr_view(body) {
        ExprView::Lam(_, _, b, _) => {
            body = b;
            true
        }
        _ => false,
    };
    (0..n).all(|_| takes()) && chk.ctx.cache_infer_type() && !chk.shows_steps()
}

/// `inferType` of the closed `value` at `levels`, [`at_new_levels`]: `Meta` infers it anew each time. A metavariable without a value
/// is to that what a parameter is: a name for a level. (Only which of two comes first in a sum goes by the names, so a type with a sum
/// isn't kept.) So it's done once, for the type at the parameters, and for what it takes, where the inference reduces nothing: a
/// reduction could give a level a value, and `Meta` has the reductions of closed terms, and the arguments of functions, by the levels
/// in them, so that others take the names again.
fn type_at_levels<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    value: ExprId,
    (params, levels): (&[NameId], &[LevelId]),
) -> R<ExprId> {
    let key = FactKey::typing_at_levels(chk, value);
    if let Some(k) = chk.facts.find(Asked::Type, key)
        && chk.has_its_names(&k)
        && chk.fits(k.took.frames())
    {
        chk.take_again(k.took, true, true)?;
        chk.recheck(Asked::Type, key, |chk| infer_type(chk, value));
        return Ok(chk.instantiate_level_params(k.value, params, levels));
    }
    let at = chk.instantiate_level_params(value, params, levels);
    let reductions = chk.reductions;
    let m = chk.meter();
    let (r, frames) = chk.count_frames(|chk| infer_type(chk, at));
    let r = r?;
    if chk.reductions != reductions {
        return Ok(r);
    }
    let again = chk.effects_since(&m).1;
    let answer = chk.answer(&m, (), again, frames, Unkeyed::All);
    let names = chk.names_hold(&m);
    if let Ok(ty) = chk.knowing_nothing(|chk| infer_type(chk, value))
        && has_plain_levels(chk, ty)
        && chk.instantiate_level_params(ty, params, levels) == r
    {
        let answer = answer.map(|()| ty);
        chk.facts.keep_in(Asked::Type, key, answer, names);
    }
    Ok(r)
}

/// Whether each universe in `e` is a parameter, perhaps with a number added, or has none.
pub(crate) fn has_plain_levels<C: crate::ReduceCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    use slean_kernel::level::LevelOps as _;
    use slean_term::LevelView;
    let st = &chk.st;
    let plain = |&l: &LevelId| {
        !st.level(l).has_param() || matches!(st.level_view(st.to_offset(l).0), LevelView::Param(_))
    };
    let other = |e| match st.expr_view(e) {
        ExprView::Sort(l) => !plain(&l),
        ExprView::Const(_, ls) => !st.levels(ls).iter().all(plain),
        _ => false,
    };
    !slean_kernel::walk::find(st, e, |_, n| n.has_level_param(), other)
}

/// The engine's own `inferType` cache, in front of Meta's, which is asked before a type is worked out
/// and gets each that is: a type asked for once stays known there, whatever is declared or set since
/// (spec 027 FR43) and in whatever local context the term is asked about (Meta's cache isn't tied to
/// one, spec 027 FR55). One Meta takes names for, worked out here without them, is not filed there.
fn engine_cache<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<ExprId>,
) -> R<ExprId> {
    if let Some(ty) = known_type(chk, e)? {
        return Ok(ty);
    }
    if let Some(ty) = metas_type(chk, e) {
        return Ok(ty);
    }
    let m = chk.meter();
    // (Meta keeps this, too.)
    let keeps = |chk: &Checker<'_, C>, r: &ExprId| !chk.st.expr(*r).has_mvar();
    let r = chk.noting_depth(|chk| crate::lean_miss(chk, &[e], k, keeps))?;
    if keeps(chk, &r) {
        let metas = !takes_names(chk, e) && C::lean_infer_insert(chk, e, r);
        keep_type(chk, &m, e, r, metas);
    }
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_ctx::{TestCtx, with_test_checker};
    use slean_term::{BinderInfo, FVarId, LevelsId};

    /// Of each variable its binder's name and info, its type with the ones before it as loose variables, and the number that its name has in the generator, from `first` on.
    fn seen(
        chk: &mut Checker<'_, TestCtx>,
        xs: &[ExprId],
        first: &Natural,
    ) -> Vec<(NameId, BinderInfo, ExprId, Natural)> {
        (xs.iter().enumerate())
            .map(|(i, &x)| {
                let d = chk.local_decl(x).expect("it's open");
                let ExprView::FVar(FVarId(k)) = chk.st.expr_view(x) else {
                    panic!("a variable");
                };
                let n = chk.ctx.mctx().fvar_ngen[&k].clone();
                let n = (0u32..9).find(|&j| first + Natural::from(j) == n);
                let ty = chk.abstract_fvars(d.ty, &xs[..i]);
                (
                    d.name,
                    d.bi,
                    ty,
                    Natural::from(n.expect("one of the next names")),
                )
            })
            .collect()
    }

    /// spec 027 FR74: the variables of a telescope that nobody looks at take their names, and aren't made. Who asks for them gets the telescope's own: with the same names, types and
    /// binders' names. Where a telescope has to reduce something it's gone through, and takes what it takes.
    #[test]
    fn variables_that_nobody_looks_at_take_their_names_alone() {
        with_test_checker(|chk| {
            let constant = |chk: &mut Checker<'_, TestCtx>, n: &str| {
                let n = chk.st.mk_name_from_dotted(n);
                chk.st.mk_const(n, LevelsId::EMPTY)
            };
            let [t, u, cls, my_eq, my_id] =
                ["T", "U", "Cls", "myEq", "myId"].map(|n| constant(chk, n));
            let [a, f, h] = ["a", "f", "h"].map(|n| chk.st.mk_name_from_dotted(n));
            let (v0, v1) = (chk.st.mk_bvar(0), chk.st.mk_bvar(1));
            let arrow = chk.st.mk_pi(a, t, u, BinderInfo::Default);
            let of_both = chk.st.mk_apps(my_eq, &[t, v1, v1]);
            let applied = chk.st.mk_app(v0, v0);
            let class = chk.st.mk_app(cls, t);
            let ty = |chk: &mut Checker<'_, TestCtx>, ds: &[(NameId, ExprId, BinderInfo)]| {
                (ds.iter().rev()).fold(u, |b, &(n, d, bi)| chk.st.mk_pi(n, d, b, bi))
            };
            let (default, implicit) = (BinderInfo::Default, BinderInfo::Implicit);
            // (the third one's type has the first variable in it, and the fourth one's is headed by the third)
            let plain = [
                (a, t, default),
                (f, arrow, implicit),
                (h, of_both, default),
                (a, applied, default),
            ];
            let plain = ty(chk, &plain);
            let one = ty(chk, &[(a, class, BinderInfo::InstImplicit)]);
            for (ty, n) in [(plain, 4), (plain, 2), (one, 1), (u, 0)] {
                let (open, named) = (chk.lctx.len(), chk.ctx.mctx().fvar_ngen.len());
                let first = chk.ctx.mctx().ngen.idx.clone();
                let taken =
                    crate::synth::names_of_a_telescope(chk, ty, n).expect("nothing to reduce");
                assert_eq!(taken.as_ref(), Some(&first));
                let next = &first + Natural::from(n as u32);
                assert_eq!(chk.ctx.mctx().ngen.idx, next);
                assert_eq!(
                    (chk.lctx.len(), chk.ctx.mctx().fvar_ngen.len()),
                    (open, named)
                );
                let later = Alternatives::Named {
                    ty,
                    first: taken,
                    num_alts: n,
                }
                .made(chk);
                assert_eq!(chk.ctx.mctx().ngen.idx, next, "they have their names");
                let later = seen(chk, &later, &first);
                let all = crate::assign::forall_bounded_telescope(chk, ty, n, |chk, xs, _| {
                    Ok(seen(chk, xs, &next))
                });
                assert_eq!(later, all.expect("no error"));
                assert_eq!(chk.ctx.mctx().ngen.idx, &next + Natural::from(n as u32));
            }
            // fewer binders than asked for, and a type that says by its value alone whether it's a class
            let one = chk.st.mk_succ(LevelId::ZERO);
            let sort = chk.st.mk_sort(one);
            let hidden = chk.st.mk_apps(my_id, &[sort, t]);
            let hidden = ty(chk, &[(a, t, default), (f, hidden, default)]);
            for (ty, n) in [(plain, 5), (hidden, 2)] {
                let before = chk.ctx.mctx().ngen.idx.clone();
                assert_eq!(crate::synth::names_of_a_telescope(chk, ty, n), None);
                assert_eq!(chk.ctx.mctx().ngen.idx, before, "nothing is done");
            }
        });
    }
}
