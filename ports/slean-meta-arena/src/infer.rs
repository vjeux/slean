//! Meta's `inferType` on the checker (Lean v4.36.0 `src/Lean/Meta/InferType.lean`; Copyright
//! (c) 2019 Microsoft Corporation, Apache 2.0): the types Meta compares and assigns, which the
//! kernel's inference builds differently. An application's type is instantiated with beta at
//! its bound-variable heads (`instantiateBetaRevRange`); a `∀`'s universe is folded with
//! `mkLevelIMax'` and normalized (`inferForallType`); a `fun`'s or `let`'s type is the
//! telescope's `mkForallFVars` (`inferLambdaType`: binder types head-beta reduced, `have`s
//! generalized, unused `let`s dropped); a projection's comes from its constructor's telescope
//! (`inferProjType`). Telescopes take fresh names from the generator.

use crate::Checker;
use crate::ctx::UnkeyedReads;
use rustc_hash::FxHashMap;
use slean_kernel::R;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, ExprView, LevelId, NameId, Terms as _, TermsMut as _};

use crate::synth::{enter_binders, scoped};
use crate::{ArenaCtx, InferFailure, beta_rev, decline};

/// Meta's `inferType` failing at `failure`: the question declines with `why`, what Meta throws
/// there recorded ([`crate::MCtx::infer_failure`]).
pub fn fail<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    failure: InferFailure,
    why: &'static str,
) -> R<T> {
    chk.ctx.mctx_mut().infer_failure = Some((failure, why));
    decline(why)
}

/// `inferType e` (`inferTypeImp`: a frame of Meta's recursion, under `withInferTypeConfig`: at least
/// `default` transparency, `all` staying `all`, with every reduction and structure eta on).
pub fn infer_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let cfg = crate::defeq::infer_type_config(chk.ctx.config());
    chk.with_inc_rec_depth(|chk| C::with_config(chk, cfg, |chk| infer(chk, e)))
}

/// [`infer_type`] inside an inference, whose configuration is `withInferTypeConfig`'s already.
fn infer_part<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    chk.with_inc_rec_depth(|chk| infer(chk, e))
}

fn infer<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    match chk.st.expr_view(e) {
        ExprView::MData(_, x) => infer(chk, x),
        ExprView::App(..) => check_cache(chk, e, |chk| {
            let (f, args) = crate::app_spine_small(&chk.st, e);
            infer_app_type(chk, f, &args)
        }),
        ExprView::Pi(..) => check_cache(chk, e, |chk| infer_forall_type(chk, e)),
        ExprView::Lam(..) | ExprView::Let(..) => {
            check_cache(chk, e, |chk| infer_lambda_type(chk, e))
        }
        ExprView::Proj(sn, i, x) => check_cache(chk, e, |chk| infer_proj_type(chk, sn, i, x)),
        // `inferConstType c us`, Meta's cache asked only with levels.
        ExprView::Const(c, ls) if chk.st.levels(ls).is_empty() => infer_const_type(chk, e, c, ls),
        ExprView::Const(c, ls) => check_cache(chk, e, |chk| infer_const_type(chk, e, c, ls)),
        ExprView::BVar(_) => fail(
            chk,
            InferFailure::LooseBVar(e),
            "inferType: a loose bound variable",
        ),
        // `inferFVarType`, `inferMVarType`: the declaration's type.
        ExprView::FVar(_) => Ok(fvar_decl(chk, e)?.ty),
        ExprView::MVar(_) => match chk.ctx.mvar_type(&mut chk.st, e) {
            Some(t) => Ok(t),
            None => fail(
                chk,
                InferFailure::UnknownMVar(e),
                "inferType: an unknown metavariable",
            ),
        },
        // Sorts and literals: the checker's rules are Meta's.
        _ => chk.infer(e),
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
        None => fail(
            chk,
            InferFailure::UnknownFVar(x),
            "getDecl: an unknown free variable",
        ),
    }
}

/// `inferConstType c us`: `instantiateTypeLevelParams`, Meta's (its `max` and `imax` simplified,
/// `Level.instantiateParams`); `getConstInfo`'s unknown constant and the levels' count are Meta's
/// errors.
fn infer_const_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    c: NameId,
    ls: slean_term::LevelsId,
) -> R<ExprId> {
    let Some(info) = chk.find_or_load_const(c) else {
        return fail(
            chk,
            InferFailure::UnknownConstant(c),
            "inferType: an unknown constant",
        );
    };
    let (ps, ty) = const_val(chk, c, &info);
    let us = chk.st.levels(ls).to_vec();
    if ps.len() != us.len() {
        return fail(
            chk,
            InferFailure::IncorrectLevels(e),
            "inferType: incorrect number of universe levels",
        );
    }
    if us.is_empty() {
        return Ok(ty);
    }
    Ok(crate::level::instantiate_level_params(chk, ty, &ps, &us))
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

/// `inferAppType f args`
fn infer_app_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, args: &[ExprId]) -> R<ExprId> {
    let mut ft = infer_part(chk, f)?;
    let mut j = 0;
    for i in 0..args.len() {
        if let ExprView::Pi(_, _, b, _) = chk.st.expr_view(ft) {
            ft = b;
            continue;
        }
        let x = instantiate_beta_rev_range(chk, ft, j, i, args);
        let w = chk.whnf(x)?;
        match chk.st.expr_view(w) {
            ExprView::Pi(_, _, b, _) => {
                j = i;
                ft = b;
            }
            _ => {
                let app = chk.st.mk_apps(f, &args[..=i]);
                return fail(
                    chk,
                    InferFailure::FunctionExpected(app),
                    "inferType: function expected",
                );
            }
        }
    }
    Ok(instantiate_beta_rev_range(chk, ft, j, args.len(), args))
}

/// `e.instantiateBetaRevRange start stop args`: the loose bound variables of `e` instantiated
/// with `args[start..stop]` (`instantiateRevRange`), an application whose head becomes one of
/// them beta-reduced (`betaRev`).
pub(crate) fn instantiate_beta_rev_range<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    start: usize,
    stop: usize,
    args: &[ExprId],
) -> ExprId {
    if chk.st.expr(e).loose_bvar_range() == 0 || stop <= start {
        return e;
    }
    let lam = args[start..stop].iter().any(|&a| {
        let a = crate::offset::consume_mdata(chk, a);
        matches!(chk.st.expr_view(a), ExprView::Lam(..))
    });
    if !lam {
        return slean_kernel::instantiate_rev(&mut chk.st, e, &args[start..stop]);
    }
    let mut ib = Ibrr {
        start,
        stop,
        args,
        cache: FxHashMap::default(),
    };
    ib.visit(chk, e, 0)
}

/// `instantiateBetaRevRange`'s traversal; one cache for both visits, as Lean's.
struct Ibrr<'a> {
    start: usize,
    stop: usize,
    args: &'a [ExprId],
    cache: FxHashMap<(ExprId, u32), ExprId>,
}

impl Ibrr<'_> {
    fn visit_bvar<C: ArenaCtx>(&self, chk: &mut Checker<'_, C>, vidx: u32, offset: u32) -> ExprId {
        let n = (self.stop - self.start) as u32;
        if vidx < offset + n {
            let a = self.args[self.stop - (vidx - offset) as usize - 1];
            slean_kernel::lift_loose_bvars(&mut chk.st, a, 0, offset)
        } else {
            chk.st.mk_bvar(vidx - n)
        }
    }

    fn visit_without_beta<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        offset: u32,
    ) -> ExprId {
        if offset >= chk.st.expr(e).loose_bvar_range() {
            return e;
        }
        match chk.st.expr_view(e) {
            ExprView::App(f, a) => {
                if let Some(&r) = self.cache.get(&(e, offset)) {
                    return r;
                }
                let r = self.visit_app(chk, f, a, offset);
                self.cache.insert((e, offset), r);
                r
            }
            _ => self.visit(chk, e, offset),
        }
    }

    fn visit_app<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        f: ExprId,
        a: ExprId,
        offset: u32,
    ) -> ExprId {
        let f = self.visit_without_beta(chk, f, offset);
        let a = self.visit(chk, a, offset);
        chk.st.mk_app(f, a)
    }

    fn visit<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId, offset: u32) -> ExprId {
        if offset >= chk.st.expr(e).loose_bvar_range() {
            return e;
        }
        if let Some(&r) = self.cache.get(&(e, offset)) {
            return r;
        }
        let r = match chk.st.expr_view(e) {
            ExprView::Pi(n, d, b, bi) => {
                let d = self.visit(chk, d, offset);
                let b = self.visit(chk, b, offset + 1);
                chk.st.mk_pi(n, d, b, bi)
            }
            ExprView::Lam(n, d, b, bi) => {
                let d = self.visit(chk, d, offset);
                let b = self.visit(chk, b, offset + 1);
                chk.st.mk_lam(n, d, b, bi)
            }
            ExprView::Let(n, t, v, b, nd) => {
                let t = self.visit(chk, t, offset);
                let v = self.visit(chk, v, offset);
                let b = self.visit(chk, b, offset + 1);
                chk.st.mk_let(n, t, v, b, nd)
            }
            ExprView::MData(m, b) => {
                let b = self.visit(chk, b, offset);
                chk.st.mk_mdata(m, b)
            }
            ExprView::Proj(s, i, b) => {
                let b = self.visit(chk, b, offset);
                chk.st.mk_proj(s, i, b)
            }
            ExprView::BVar(vidx) => self.visit_bvar(chk, vidx, offset),
            ExprView::App(f, a) => {
                let head = chk.st.app_head(e);
                if chk.st.expr(head).kind() == slean_term::ExprKind::BVar {
                    let (_, rargs) = crate::app_spine_small(&chk.st, e);
                    let h = self.visit(chk, head, offset);
                    let mut vargs = crate::SpineArgs::with_capacity(rargs.len());
                    for &x in &rargs {
                        vargs.push(self.visit(chk, x, offset));
                    }
                    beta_rev(chk, h, &vargs, false)
                } else {
                    self.visit_app(chk, f, a, offset)
                }
            }
            _ => e,
        };
        self.cache.insert((e, offset), r);
        r
    }
}

/// `getLevel type`: the universe of `type`'s sort (`Lean/Meta/InferType.lean`): `inferType` (its
/// configuration: at least `default` transparency), then `whnfD`, whatever the caller's
/// transparency (`simpMatchCore`'s `withReducible` would leave a definition such as `TypeVec n`
/// folded).
pub fn get_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<LevelId> {
    let tt = infer_type(chk, ty)?;
    let tt = crate::funinfo::default_whnf(chk, tt)?;
    match chk.st.expr_view(tt) {
        ExprView::Sort(l) => Ok(l),
        ExprView::MVar(_) if crate::is_assignable(chk, tt) => {
            let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let sort_u = chk.st.mk_sort(u);
            chk.ctx.mctx_mut().assign(tt, sort_u);
            Ok(u)
        }
        _ => fail(
            chk,
            InferFailure::TypeExpected(ty),
            "getLevel: type expected",
        ),
    }
}

/// `inferForallType e`
fn infer_forall_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    // `forallTelescope`: a fresh free variable (a name of the generator) per binder. As Lean's
    // `forallTelescopeReducingAux` does, each binder's type is instantiated with the variables
    // so far (`instantiateRevRange`), and the body once, at the end: instantiating the body
    // per binder cost the rest of the term at each one (spec 027 FR41).
    let mut xs = Vec::new();
    let mut t = e;
    while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t) {
        if chk.ctx.follows_lean_caches() {
            chk.ctx.mctx_mut().skip_name();
        }
        let d = chk.instantiate_rev(d, &xs);
        let x = chk.mk_local_decl(n, d, bi);
        xs.push(x);
        t = b;
    }
    let t = chk.instantiate_rev(t, &xs);
    // `withNewLocalInstancesImp xs 0`: the class-typed binders' `isClass?`, which take names.
    scoped(chk, |chk| {
        enter_binders(chk, &xs);
        if chk.ctx.follows_lean_caches() {
            crate::synth::with_new_local_instances(chk, &xs)?;
        }
        let mut lvl = get_level(chk, t)?;
        for &x in xs.iter().rev() {
            let xt = infer_part(chk, x)?;
            let xl = get_level(chk, xt)?;
            lvl = crate::level::mk_level_imax_prime(chk, xl, lvl);
        }
        let lvl = crate::level::normalize(chk, lvl);
        Ok(chk.st.mk_sort(lvl))
    })
}

/// `inferLambdaType e`: `lambdaLetTelescope e fun xs b => mkForallFVars xs (← inferType b)`.
fn infer_lambda_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    // The telescope: a fresh free variable per `fun` and `let`, a `have` keeping its flag; each
    // binder's type and value instantiated with the variables so far, the body once, at the
    // end (`lambdaLetTelescope`'s `instantiateRevRange`, see [`infer_forall_type`]).
    let mut xs: Vec<ExprId> = Vec::new();
    // Each `let`'s or `have`'s value and `nonDep` flag (`None` for a `fun`).
    let mut lets: Vec<Option<(ExprId, bool)>> = Vec::new();
    let mut t = e;
    loop {
        match chk.st.expr_view(t) {
            ExprView::Lam(n, d, b, bi) => {
                if chk.ctx.follows_lean_caches() {
                    chk.ctx.mctx_mut().skip_name();
                }
                let d = chk.instantiate_rev(d, &xs);
                let x = chk.mk_local_decl(n, d, bi);
                xs.push(x);
                lets.push(None);
                t = b;
            }
            ExprView::Let(n, ty, v, b, nd) => {
                if chk.ctx.follows_lean_caches() {
                    chk.ctx.mctx_mut().skip_name();
                }
                let ty = chk.instantiate_rev(ty, &xs);
                let v = chk.instantiate_rev(v, &xs);
                // A `have`'s value is hidden from reduction, kept for `mkForallFVars`.
                let x = chk.mk_let_or_have_decl(n, ty, v, nd);
                xs.push(x);
                lets.push(Some((v, nd)));
                t = b;
            }
            _ => break,
        }
    }
    let t = chk.instantiate_rev(t, &xs);
    // `lambdaTelescope`'s `finish`: `withNewLocalInstancesImp xs 0`.
    scoped(chk, |chk| {
        enter_binders(chk, &xs);
        if chk.ctx.follows_lean_caches() {
            crate::synth::with_new_local_instances(chk, &xs)?;
        }
        let body = infer_part(chk, t)?;
        mk_forall_fvars(chk, &xs, &lets, body)
    })
}

/// `mkForallFVars (generalizeNondepLet := false) xs e` (`usedOnly := false`,
/// `usedLetOnly := true`) over the checker's local declarations: a `let` or `have` the body
/// uses stays one.
fn mk_forall_fvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    lets: &[Option<(ExprId, bool)>],
    e: ExprId,
) -> R<ExprId> {
    // `abstractRange` runs `elimMVarDeps` on the body, binder types and values: the assigned
    // expression metavariables instantiated ([`crate::elim_inst`]).
    let e = crate::elim_inst(chk, e);
    let mut r = chk.abstract_fvars(e, xs);
    for i in (0..xs.len()).rev() {
        let Some(d) = chk.local_decl(xs[i]) else {
            return decline("mkForallFVars: an unknown free variable");
        };
        match lets[i] {
            Some((v, nondep)) => {
                if crate::assign::has_loose_bvar(chk, r, 0) {
                    let ty = crate::elim_inst(chk, d.ty);
                    let ty = chk.abstract_fvars(ty, &xs[..i]);
                    let v = crate::elim_inst(chk, v);
                    let v = chk.abstract_fvars(v, &xs[..i]);
                    r = chk.st.mk_let(d.name, ty, v, r, nondep);
                } else {
                    r = crate::assign::lower_loose_bvars(chk, r);
                }
            }
            None => {
                let ty = crate::assign::head_beta(chk, d.ty);
                let ty = crate::elim_inst(chk, ty);
                let ty = chk.abstract_fvars(ty, &xs[..i]);
                r = chk.st.mk_pi(d.name, ty, r, d.bi);
            }
        }
    }
    Ok(r)
}

/// `inferProjType structName idx e`
fn infer_proj_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    sn: NameId,
    idx: u32,
    e: ExprId,
) -> R<ExprId> {
    let st = infer_part(chk, e)?;
    let st = chk.whnf(st)?;
    // "invalid projection", with the projection and the structure's type.
    let invalid = |chk: &mut Checker<'_, C>| {
        let p = chk.st.mk_proj(sn, idx, e);
        fail(
            chk,
            InferFailure::InvalidProjection(p, st),
            "inferType: invalid projection",
        )
    };
    let (sf, sargs) = crate::app_spine_small(&chk.st, st);
    let ExprView::Const(c, ls) = chk.st.expr_view(sf) else {
        return invalid(chk);
    };
    // `matchConstStruct`: an inductive type with one constructor; its name the projection's.
    let Some(info) = chk.find_or_load_const(c) else {
        return invalid(chk);
    };
    let ConstantInfo::Induct(ind) = &*info else {
        return invalid(chk);
    };
    let (num_params, num_indices) = (ind.num_params as usize, ind.num_indices as usize);
    let [ctor] = ind.ctors[..] else {
        return invalid(chk);
    };
    if c != sn {
        return invalid(chk);
    }
    if !matches!(
        chk.find_or_load_const(ctor).as_deref(),
        Some(ConstantInfo::Ctor(_))
    ) {
        return invalid(chk);
    }
    if num_params + num_indices != sargs.len() {
        return invalid(chk);
    }
    let ctor_e = chk.st.mk_const(ctor, ls);
    let mut ct = infer_app_type(chk, ctor_e, &sargs[..num_params])?;
    // `ct` with its loose bound variables the projections of `projs` (Lean instantiates each
    // field's binder at once, `body.instantiate1 (mkProj structName i e)`): a field's type is
    // instantiated where it is reduced or returned, not every later field's at each step. `whnf`
    // of a `∀` is itself.
    let mut projs: Vec<ExprId> = Vec::new();
    for i in 0..idx {
        if !matches!(chk.st.expr_view(ct), ExprView::Pi(..)) {
            ct = chk.instantiate_rev(ct, &projs);
            projs.clear();
            ct = chk.whnf(ct)?;
        }
        let ExprView::Pi(_, _, b, _) = chk.st.expr_view(ct) else {
            return invalid(chk);
        };
        projs.push(chk.st.mk_proj(sn, i, e));
        ct = b;
    }
    if !matches!(chk.st.expr_view(ct), ExprView::Pi(..)) {
        ct = chk.instantiate_rev(ct, &projs);
        projs.clear();
        ct = chk.whnf(ct)?;
    }
    let ExprView::Pi(_, d, _, _) = chk.st.expr_view(ct) else {
        return invalid(chk);
    };
    let d = chk.instantiate_rev(d, &projs);
    Ok(consume_type_annotations(chk, d))
}

/// `Expr.consumeTypeAnnotations`: the `optParam`, `autoParam`, `outParam` and `semiOutParam`
/// applications around `e` removed.
fn consume_type_annotations<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let two = [
        C::static_name(chk, "optParam"),
        C::static_name(chk, "autoParam"),
    ];
    let one = [
        C::static_name(chk, "outParam"),
        C::static_name(chk, "semiOutParam"),
    ];
    let mut e = e;
    loop {
        let ne = chk.st.expr(e);
        if ne.kind() != slean_term::ExprKind::App {
            return e;
        }
        let f = ne.app_fn();
        let nf = chk.st.expr(f);
        match nf.kind() {
            slean_term::ExprKind::Const => {
                let c = NameId(nf.raw_a());
                if one.contains(&c) {
                    e = ne.app_arg();
                } else {
                    return e;
                }
            }
            slean_term::ExprKind::App => {
                let g = nf.app_fn();
                let ng = chk.st.expr(g);
                if ng.kind() == slean_term::ExprKind::Const && two.contains(&NameId(ng.raw_a())) {
                    e = nf.app_arg();
                } else {
                    return e;
                }
            }
            _ => return e,
        }
    }
}

/// `checkInferTypeCache e k`: the type of a term without metavariables, kept for the configuration
/// ([`crate::Caches`]).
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
    // `cacheInferType := false`: Meta's cache is neither read nor filed, and every inference
    // takes its telescopes' names again (the engine's own memo replays them).
    if chk.ctx.follows_lean_caches() && !chk.ctx.cache_infer_type() {
        return engine_cache(chk, e, k);
    }
    // A telescope's inference takes the generator's names (`mkFreshFVarId`), and `diagnostics`
    // counts what an inference unfolds, when Meta computes it, on a miss of Meta's cache
    // (`checkInferTypeCache`): a hit there takes none and counts nothing.
    if chk.ctx.mctx().silent == 0 {
        let takes_names = takes_names(chk, e);
        if chk.ctx.follows_lean_caches() && takes_names
            || chk.counts.is_some() && chk.ctx.follows_lean_fun_info()
        {
            return meta_cache(chk, e, k);
        }
        // Another question follows that cache for such a type: a later question, which finds the
        // type there, takes no names for it.
        if takes_names && chk.ctx.cache_infer_type() {
            if let Some(ty) = chk.kept_meta_infer(e) {
                return Ok(ty);
            }
            if !crate::synth::mentions_checker_fvar(chk, e, &[]) && chk.ctx.follow_lean_caches(true)
            {
                let r = meta_cache(chk, e, k);
                chk.ctx.follow_lean_caches(false);
                return r;
            }
        }
    }
    // A type without free variables the engine keeps from question to question: worked out
    // without names, which must not depend on what it kept (spec 001 DEC-9).
    if !chk.ctx.follows_lean_caches() && !chk.st.expr(e).has_fvar() {
        return crate::silently(chk, |chk| engine_cache(chk, e, k));
    }
    engine_cache(chk, e, k)
}

/// Meta's `inferType` cache, followed: its entry for `e`, else the type worked out as Meta does on a
/// miss, taking names, and filed there.
fn meta_cache<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<ExprId>,
) -> R<ExprId> {
    if let Some(ty) = C::lean_infer_cached(chk, e) {
        chk.ctx.note_unkeyed(UnkeyedReads::ANY);
        return Ok(ty);
    }
    let unkeyed = chk.ctx.unkeyed_reads();
    let r = chk.noting_depth(|chk| crate::lean_miss(chk, k))?;
    if !chk.st.expr(r).has_mvar() {
        let reads = chk.ctx.unkeyed_reads().since(unkeyed);
        if reads != 0 {
            chk.ctx.note_reads_unkeyed(e);
        }
        C::lean_infer_insert(chk, e, r);
        chk.keep_meta_infer(e, r, reads);
    }
    Ok(r)
}

/// Whether Meta's inference of `e` opens a telescope (`inferForallType`, `inferLambdaType`, or an
/// application of a `fun` or `let`, `inferAppType`'s `inferType f`).
fn takes_names<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    let mut h = e;
    while let ExprView::App(f, _) = chk.st.expr_view(h) {
        h = f;
    }
    matches!(
        chk.st.expr_view(h),
        ExprView::Pi(..) | ExprView::Lam(..) | ExprView::Let(..)
    )
}

/// `forallBoundedTelescope (← inferType aux) numAlts`'s variables (`reduceMatcher?`'s
/// alternatives, named by the generator): the telescope's own, outside any local context.
pub fn matcher_alternatives<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    aux: ExprId,
    num_alts: usize,
) -> R<Vec<ExprId>> {
    let ty = infer_type(chk, aux)?;
    crate::assign::forall_bounded_telescope(chk, ty, num_alts, |_, xs, _| Ok(xs.to_vec()))
}

/// The generator's names `reduceMatcher?` takes before it reduces `aux` (the matcher's value
/// applied to its prefix): `inferType auxApp`, then `forallBoundedTelescope auxAppType numAlts`
/// (Lean v4.36.0 `src/Lean/Meta/WHNF.lean`), where the engine follows Meta's caches.
pub fn matcher_names<C: ArenaCtx>(chk: &mut Checker<'_, C>, aux: ExprId, num_alts: usize) -> R<()> {
    if !chk.ctx.follows_lean_caches() || chk.ctx.mctx().silent > 0 {
        return Ok(());
    }
    let ty = infer_type(chk, aux)?;
    crate::assign::forall_bounded_telescope(chk, ty, num_alts, |_, _, _| Ok(()))
}

/// The engine's own `inferType` cache, and Meta's for a type whose inference reads what no key
/// holds ([`UnkeyedReads`]): Meta's keeps it whatever that is since (spec 027 FR43). One Meta takes
/// names for, worked out here without them, is not filed there.
fn engine_cache<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<ExprId>,
) -> R<ExprId> {
    if let Some(ty) = chk.kept_meta_infer(e) {
        return Ok(ty);
    }
    let filed = chk.ctx.cache_infer_type();
    let reads_unkeyed = filed && chk.ctx.reads_unkeyed(e);
    // Lean's cache isn't tied to a local context: a type asked for in the variables' scope is one after
    // it, and one never asked for is an exception there (spec 027 FR55). So what it has of a term with
    // variables is what Lean's would have.
    let open = filed
        && chk.st.expr(e).has_fvar()
        && (chk.lctx.is_empty() || !crate::synth::mentions_checker_fvar(chk, e, &[]));
    if open && let Some(ty) = C::lean_infer_cached(chk, e) {
        chk.keep_meta_infer(e, ty, 0);
        return Ok(ty);
    }
    if !open
        && reads_unkeyed
        && let Some(ty) = C::lean_infer_cached(chk, e)
    {
        chk.ctx.note_unkeyed(UnkeyedReads::ANY);
        chk.keep_meta_infer(e, ty, UnkeyedReads::ANY);
        return Ok(ty);
    }
    let (unkeyed, mark) = (chk.ctx.unkeyed_reads(), chk.lean_mark());
    let r = chk.noting_depth(k);
    let reads = chk.ctx.unkeyed_reads().since(unkeyed);
    if reads != 0 && filed && !reads_unkeyed {
        chk.ctx.note_reads_unkeyed(e);
        if let Some(ty) = C::lean_infer_cached(chk, e) {
            chk.forget_since(mark);
            chk.ctx.note_unkeyed(UnkeyedReads::ANY);
            chk.keep_meta_infer(e, ty, UnkeyedReads::ANY);
            return Ok(ty);
        }
    }
    let r = r?;
    if !chk.st.expr(r).has_mvar() {
        if filed && (reads != 0 || open) && !takes_names(chk, e) {
            C::lean_infer_insert(chk, e, r);
        }
        chk.keep_meta_infer(e, r, reads);
    }
    Ok(r)
}

// ---------------------------------------------------------------------------------------------
// `isProp`, `isProof` and their quick approximations (`src/Lean/Meta/InferType.lean`): they decide
// most terms from the head's type without `inferType`, so without the names its telescopes take.

use crate::defeq::LB;

/// `isAlwaysZero u`
fn is_always_zero<C: ArenaCtx>(chk: &Checker<'_, C>, u: LevelId) -> bool {
    use slean_term::LevelView as L;
    match chk.st.level_view(u) {
        L::Zero => true,
        L::Max(a, b) => is_always_zero(chk, a) && is_always_zero(chk, b),
        L::IMax(_, b) => is_always_zero(chk, b),
        _ => false,
    }
}

/// `isArrowProp type n`
fn is_arrow_prop<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, n: usize) -> LB {
    match chk.st.expr_view(e) {
        ExprView::Sort(u) if n == 0 => {
            let u = crate::inst_level(chk, u);
            LB::of(is_always_zero(chk, u))
        }
        ExprView::Pi(..) if n == 0 => LB::False,
        ExprView::Pi(_, _, b, _) => is_arrow_prop(chk, b, n - 1),
        ExprView::Let(_, _, _, b, _) => is_arrow_prop(chk, b, n),
        ExprView::MData(_, x) => is_arrow_prop(chk, x, n),
        _ => LB::Undef,
    }
}

/// `isPropQuickApp f n`
fn is_prop_quick_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, n: usize) -> R<LB> {
    Ok(match chk.st.expr_view(f) {
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            let t = infer(chk, f)?;
            is_arrow_prop(chk, t, n)
        }
        ExprView::App(g, _) => return is_prop_quick_app(chk, g, n + 1),
        ExprView::MData(_, x) => return is_prop_quick_app(chk, x, n),
        ExprView::Let(_, _, _, b, _) => return is_prop_quick_app(chk, b, n),
        ExprView::Lam(..) if n == 0 => LB::False,
        ExprView::Lam(_, _, b, _) => return is_prop_quick_app(chk, b, n - 1),
        _ => LB::Undef,
    })
}

/// `isPropQuick e`
pub(crate) fn is_prop_quick<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<LB> {
    Ok(match chk.st.expr_view(e) {
        ExprView::BVar(_) | ExprView::Proj(..) => LB::Undef,
        ExprView::NatSmall(_)
        | ExprView::NatBig(_)
        | ExprView::Str(_)
        | ExprView::Sort(_)
        | ExprView::Lam(..) => LB::False,
        ExprView::Let(_, _, _, b, _) | ExprView::Pi(_, _, b, _) | ExprView::MData(_, b) => {
            return is_prop_quick(chk, b);
        }
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            let t = infer(chk, e)?;
            is_arrow_prop(chk, t, 0)
        }
        ExprView::App(..) => {
            let (f, nargs) = crate::app_head_arity(&chk.st, e);
            return is_prop_quick_app(chk, f, nargs);
        }
    })
}

/// `isProp e`: `isPropQuick`, then the sort of `e`'s type.
pub fn is_prop<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    match is_prop_quick(chk, e)? {
        LB::True => Ok(true),
        LB::False => Ok(false),
        LB::Undef => {
            let t = infer_type(chk, e)?;
            let t = crate::funinfo::default_whnf(chk, t)?;
            Ok(match chk.st.expr_view(t) {
                ExprView::Sort(u) => {
                    let u = crate::inst_level(chk, u);
                    is_always_zero(chk, u)
                }
                _ => false,
            })
        }
    }
}

/// `ArrowPropResult`
pub(crate) enum ArrowProp {
    No,
    Yes,
    Unknown,
    /// The result type is bound variable `idx` applied to `num_args` arguments
    /// ([`crate::rules::arrow_result_var`]).
    BVar(u32, usize),
}

/// `Level.isNeverZero`
pub(crate) fn is_never_zero<C: ArenaCtx>(chk: &Checker<'_, C>, u: LevelId) -> bool {
    use slean_term::LevelView as L;
    match chk.st.level_view(u) {
        L::Succ(_) => true,
        L::Max(a, b) => is_never_zero(chk, a) || is_never_zero(chk, b),
        L::IMax(_, b) => is_never_zero(chk, b),
        _ => false,
    }
}

/// `isArrowProposition' type n`
fn is_arrow_proposition_aux<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    n: usize,
) -> R<ArrowProp> {
    let process = |chk: &mut Checker<'_, C>, r: ArrowProp, t: ExprId| match r {
        ArrowProp::BVar(0, k) => crate::rules::check_prop(chk, t, k),
        ArrowProp::BVar(i, k) => ArrowProp::BVar(i - 1, k),
        r => r,
    };
    match chk.st.expr_view(e) {
        ExprView::Pi(_, t, b, _) if n > 0 => {
            let r = is_arrow_proposition_aux(chk, b, n - 1)?;
            Ok(process(chk, r, t))
        }
        ExprView::Let(_, t, _, b, _) => {
            let r = is_arrow_proposition_aux(chk, b, n)?;
            Ok(process(chk, r, t))
        }
        ExprView::MData(_, x) => is_arrow_proposition_aux(chk, x, n),
        _ if n == 0 => Ok(match crate::rules::arrow_result_var(chk, e) {
            Some((i, nargs)) => ArrowProp::BVar(i, nargs),
            None => match is_prop_quick(chk, e)? {
                LB::True => ArrowProp::Yes,
                LB::False => ArrowProp::No,
                LB::Undef => ArrowProp::Unknown,
            },
        }),
        _ => Ok(ArrowProp::Unknown),
    }
}

/// `isArrowProposition type n`
fn is_arrow_proposition<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, n: usize) -> R<LB> {
    Ok(match is_arrow_proposition_aux(chk, e, n)? {
        ArrowProp::Yes => LB::True,
        ArrowProp::No => LB::False,
        _ => LB::Undef,
    })
}

/// `isProofQuickApp f n`
fn is_proof_quick_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, n: usize) -> R<LB> {
    match chk.st.expr_view(f) {
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            let t = infer(chk, f)?;
            is_arrow_proposition(chk, t, n)
        }
        ExprView::App(g, _) => is_proof_quick_app(chk, g, n + 1),
        ExprView::MData(_, x) => is_proof_quick_app(chk, x, n),
        ExprView::Let(_, _, _, b, _) => is_proof_quick_app(chk, b, n),
        ExprView::Lam(_, _, b, _) if n == 0 => is_proof_quick(chk, b),
        ExprView::Lam(_, _, b, _) => is_proof_quick_app(chk, b, n - 1),
        _ => Ok(LB::Undef),
    }
}

/// `isProofQuick e`
pub(crate) fn is_proof_quick<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<LB> {
    match chk.st.expr_view(e) {
        ExprView::BVar(_) | ExprView::Proj(..) => Ok(LB::Undef),
        ExprView::NatSmall(_)
        | ExprView::NatBig(_)
        | ExprView::Str(_)
        | ExprView::Sort(_)
        | ExprView::Pi(..) => Ok(LB::False),
        ExprView::Lam(_, _, b, _) | ExprView::Let(_, _, _, b, _) | ExprView::MData(_, b) => {
            is_proof_quick(chk, b)
        }
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            let t = infer(chk, e)?;
            is_arrow_proposition(chk, t, 0)
        }
        ExprView::App(..) => {
            let f = chk.st.app_head(e);
            let n = chk.st.app_num_args(e);
            is_proof_quick_app(chk, f, n)
        }
    }
}

/// `isProof e`: `isProofQuick`, then whether `e`'s type is a proposition (`isProp`).
pub fn is_proof<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    match is_proof_quick(chk, e)? {
        LB::True => Ok(true),
        LB::False => Ok(false),
        LB::Undef => {
            let t = infer_type(chk, e)?;
            is_prop(chk, t)
        }
    }
}

/// `isArrowType type n`
fn is_arrow_type<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, n: usize) -> LB {
    match chk.st.expr_view(e) {
        ExprView::Sort(_) if n == 0 => LB::True,
        ExprView::Pi(..) if n == 0 => LB::False,
        ExprView::Pi(_, _, b, _) => is_arrow_type(chk, b, n - 1),
        ExprView::Let(_, _, _, b, _) => is_arrow_type(chk, b, n),
        ExprView::MData(_, x) => is_arrow_type(chk, x, n),
        _ => LB::Undef,
    }
}

/// `isTypeQuickApp f n`
fn is_type_quick_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, n: usize) -> R<LB> {
    match chk.st.expr_view(f) {
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            let t = infer(chk, f)?;
            Ok(is_arrow_type(chk, t, n))
        }
        ExprView::App(g, _) => is_type_quick_app(chk, g, n + 1),
        ExprView::MData(_, x) => is_type_quick_app(chk, x, n),
        ExprView::Let(_, _, _, b, _) => is_type_quick_app(chk, b, n),
        ExprView::Lam(..) if n == 0 => Ok(LB::False),
        ExprView::Lam(_, _, b, _) => is_type_quick_app(chk, b, n - 1),
        _ => Ok(LB::Undef),
    }
}

/// `isTypeQuick e`
fn is_type_quick<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<LB> {
    match chk.st.expr_view(e) {
        ExprView::BVar(_) | ExprView::Proj(..) => Ok(LB::Undef),
        ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_) | ExprView::Lam(..) => {
            Ok(LB::False)
        }
        ExprView::Sort(_) | ExprView::Pi(..) => Ok(LB::True),
        ExprView::Let(_, _, _, b, _) | ExprView::MData(_, b) => is_type_quick(chk, b),
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            let t = infer(chk, e)?;
            Ok(is_arrow_type(chk, t, 0))
        }
        ExprView::App(..) => {
            let (f, n) = crate::app_head_arity(&chk.st, e);
            is_type_quick_app(chk, f, n)
        }
    }
}

/// `isType e`: `isTypeQuick`, then whether `e`'s type reduces to a sort (`whnfD`).
pub fn is_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    match is_type_quick(chk, e)? {
        LB::True => Ok(true),
        LB::False => Ok(false),
        LB::Undef => {
            let t = infer_type(chk, e)?;
            let t = crate::funinfo::default_whnf(chk, t)?;
            Ok(matches!(chk.st.expr_view(t), ExprView::Sort(_)))
        }
    }
}

/// `typeFormerTypeLevel type`: `u` when `type` is `Sort u` or reduces (`whnfD`) to `∀ xs, Sort u`,
/// a fresh free variable (a name of the generator) per binder opened
/// (`withLocalDeclNoLocalInstanceUpdate`).
pub fn type_former_type_level<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
) -> R<Option<LevelId>> {
    // `typeFormerTypeLevelQuick`
    let mut t = ty;
    loop {
        match chk.st.expr_view(t) {
            ExprView::Pi(_, _, b, _) => t = b,
            ExprView::Sort(u) => return Ok(Some(u)),
            _ => break,
        }
    }
    scoped(chk, |chk| {
        let (mut t, mut xs) = (ty, Vec::new());
        loop {
            match chk.st.expr_view(t) {
                ExprView::Sort(u) => return Ok(Some(u)),
                ExprView::Pi(n, d, b, bi) => {
                    let d = chk.instantiate_rev(d, &xs);
                    let x = crate::fresh_local(chk, n, d, bi, None);
                    enter_binders(chk, &[x]);
                    xs.push(x);
                    t = b;
                }
                _ => {
                    let w = chk.instantiate_rev(t, &xs);
                    let w = crate::funinfo::default_whnf(chk, w)?;
                    match chk.st.expr_view(w) {
                        ExprView::Sort(u) => return Ok(Some(u)),
                        ExprView::Pi(..) => {
                            t = w;
                            xs.clear();
                        }
                        _ => return Ok(None),
                    }
                }
            }
        }
    })
}
