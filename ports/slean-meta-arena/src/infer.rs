//! Meta's `inferType` on the checker (Lean v4.36.0 `src/Lean/Meta/InferType.lean`; Copyright
//! (c) 2019 Microsoft Corporation, Apache 2.0): the types Meta compares and assigns, which the
//! kernel's inference builds differently. An application's type is instantiated with beta at
//! its bound-variable heads (`instantiateBetaRevRange`); a `∀`'s universe is folded with
//! `mkLevelIMax'` and normalized (`inferForallType`); a `fun`'s or `let`'s type is the
//! telescope's `mkForallFVars` (`inferLambdaType`: binder types head-beta reduced, `have`s
//! generalized, unused `let`s dropped); a projection's comes from its constructor's telescope
//! (`inferProjType`). Telescopes take fresh names from the generator.

use crate::Checker;
use rustc_hash::FxHashMap;
use slean_kernel::R;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, ExprView, LevelId, NameId, Terms as _, TermsMut as _};

use crate::{ArenaCtx, beta_rev, decline};

/// `inferType e` (`inferTypeImp` under `withInferTypeConfig`: at least `default` transparency,
/// `all` staying `all`, with every reduction and structure eta on).
pub fn infer_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let cfg = crate::defeq::infer_type_config(chk.ctx.config());
    C::with_config(chk, cfg, |chk| infer(chk, e))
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
        ExprView::Const(c, ls) if !chk.st.levels(ls).is_empty() => check_cache(chk, e, |chk| {
            // `inferConstType c us`: `instantiateTypeLevelParams`, Meta's (its `max` and `imax`
            // simplified, `Level.instantiateParams`).
            let Some(info) = chk.find_or_load_const(c) else {
                return decline("inferType: an unknown constant");
            };
            let (ps, ty) = (info.cval().level_params.clone(), info.cval().ty);
            let us = chk.st.levels(ls).to_vec();
            if ps.len() != us.len() {
                return decline("inferType: incorrect number of universe levels");
            }
            Ok(crate::level::instantiate_level_params(chk, ty, &ps, &us))
        }),
        ExprView::BVar(_) => decline("inferType: a loose bound variable"),
        // Constants, free variables, metavariables, sorts and literals: the checker's rules are
        // Meta's.
        _ => chk.infer(e),
    }
}

/// `inferAppType f args`
fn infer_app_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, args: &[ExprId]) -> R<ExprId> {
    let mut ft = infer(chk, f)?;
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
            _ => return decline("inferType: function expected"),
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
        let mut a = a;
        while let ExprView::MData(_, x) = chk.st.expr_view(a) {
            a = x;
        }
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
pub(crate) fn get_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<LevelId> {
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
        _ => decline("getLevel: type expected"),
    }
}

/// `inferForallType e`
fn infer_forall_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    // `forallTelescope`: a fresh free variable (a name of the generator) per binder.
    let mut xs = Vec::new();
    let mut t = e;
    while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t) {
        if chk.ctx.follows_lean_caches() {
            chk.ctx.mctx_mut().skip_name();
        }
        let x = chk.mk_local_decl(n, d, bi);
        xs.push(x);
        t = chk.instantiate_body(b, x);
    }
    // `withNewLocalInstancesImp xs 0`: the class-typed binders' `isClass?`, which take names.
    if chk.ctx.follows_lean_caches() {
        crate::synth::with_new_local_instances(chk, &xs, 0, None)?;
    }
    let mut lvl = get_level(chk, t)?;
    for &x in xs.iter().rev() {
        let xt = infer(chk, x)?;
        let xl = get_level(chk, xt)?;
        lvl = crate::level::mk_level_imax_prime(chk, xl, lvl);
    }
    let lvl = crate::level::normalize(chk, lvl);
    Ok(chk.st.mk_sort(lvl))
}

/// `inferLambdaType e`: `lambdaLetTelescope e fun xs b => mkForallFVars xs (← inferType b)`.
fn infer_lambda_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    // The telescope: a fresh free variable per `fun` and `let`, a `have` keeping its flag.
    let mut xs: Vec<ExprId> = Vec::new();
    let mut nondep: Vec<bool> = Vec::new();
    let mut t = e;
    loop {
        match chk.st.expr_view(t) {
            ExprView::Lam(n, d, b, bi) => {
                if chk.ctx.follows_lean_caches() {
                    chk.ctx.mctx_mut().skip_name();
                }
                let x = chk.mk_local_decl(n, d, bi);
                xs.push(x);
                nondep.push(false);
                t = chk.instantiate_body(b, x);
            }
            ExprView::Let(n, ty, v, b, nd) => {
                if chk.ctx.follows_lean_caches() {
                    chk.ctx.mctx_mut().skip_name();
                }
                let x = chk.mk_let_decl(n, ty, v);
                xs.push(x);
                nondep.push(nd);
                t = chk.instantiate_body(b, x);
            }
            _ => break,
        }
    }
    // `lambdaTelescope`'s `finish`: `withNewLocalInstancesImp xs 0`.
    if chk.ctx.follows_lean_caches() {
        crate::synth::with_new_local_instances(chk, &xs, 0, None)?;
    }
    let body = infer(chk, t)?;
    mk_forall_fvars(chk, &xs, &nondep, body)
}

/// `mkForallFVars (generalizeNondepLet := false) xs e` (`usedOnly := false`,
/// `usedLetOnly := true`) over the checker's local declarations: a `let` or `have` the body
/// uses stays one.
fn mk_forall_fvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    nondep: &[bool],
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
        match d.value {
            Some(v) => {
                if crate::assign::has_loose_bvar(chk, r, 0) {
                    let ty = crate::elim_inst(chk, d.ty);
                    let ty = chk.abstract_fvars(ty, &xs[..i]);
                    let v = crate::elim_inst(chk, v);
                    let v = chk.abstract_fvars(v, &xs[..i]);
                    r = chk.st.mk_let(d.name, ty, v, r, nondep[i]);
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
    let st = infer(chk, e)?;
    let st = chk.whnf(st)?;
    let (sf, sargs) = crate::app_spine_small(&chk.st, st);
    let ExprView::Const(c, ls) = chk.st.expr_view(sf) else {
        return decline("inferType: invalid projection");
    };
    let Some(info) = chk.find_or_load_const(c) else {
        return decline("inferType: invalid projection");
    };
    let ConstantInfo::Induct(ind) = &*info else {
        return decline("inferType: invalid projection");
    };
    let (num_params, num_indices) = (ind.num_params as usize, ind.num_indices as usize);
    let [ctor] = ind.ctors[..] else {
        return decline("inferType: invalid projection");
    };
    if num_params + num_indices != sargs.len() {
        return decline("inferType: invalid projection");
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
            return decline("inferType: invalid projection");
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
        return decline("inferType: invalid projection");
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

/// `checkInferTypeCache e k`: the type of a term without metavariables, cached for the question
/// and, for a closed term, for the session ([`ArenaCtx::infer_memo`]).
fn check_cache<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<ExprId>,
) -> R<ExprId> {
    if chk.st.expr(e).has_mvar() {
        return k(chk);
    }
    // A telescope's inference takes the generator's names (`mkFreshFVarId`) when Meta computes
    // it, on a miss of Meta's cache (`checkInferTypeCache`): a hit there takes none, the type
    // worked out from the engine's own caches or again without names.
    if chk.ctx.follows_lean_caches() && chk.ctx.mctx().silent == 0 && takes_names(chk, e) {
        let key = (chk.ctx.lean_config_key(), e);
        if !chk.ctx.mctx().lean_infer_seen.contains(&key) && !C::lean_infer_cached(chk, e) {
            let r = crate::lean_miss(chk, k)?;
            if !chk.st.expr(r).has_mvar() {
                chk.ctx.mctx_mut().lean_infer_seen.insert(key);
                C::lean_infer_insert(chk, e, r);
                chk.ctx.mctx_mut().infer_done.insert(e, r);
            }
            return Ok(r);
        }
        chk.ctx.mctx_mut().silent += 1;
        let r = engine_cache(chk, e, k);
        chk.ctx.mctx_mut().silent -= 1;
        return r;
    }
    engine_cache(chk, e, k)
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

/// The generator's names `reduceMatcher?` takes before it reduces `aux` (the matcher's value
/// applied to its prefix): `inferType auxApp`, then `forallBoundedTelescope auxAppType numAlts`
/// (Lean v4.36.0 `src/Lean/Meta/WHNF.lean`), where the engine follows Meta's caches.
pub fn matcher_names<C: ArenaCtx>(chk: &mut Checker<'_, C>, aux: ExprId, num_alts: usize) -> R<()> {
    if !chk.ctx.follows_lean_caches() || chk.ctx.mctx().silent > 0 {
        return Ok(());
    }
    let ty = infer_type(chk, aux)?;
    crate::assign::forall_bounded_telescope(chk, ty, num_alts)?;
    Ok(())
}

/// The engine's own `inferType` caches: the question's, then the session's for a closed term.
fn engine_cache<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<ExprId>,
) -> R<ExprId> {
    if let Some(&ty) = chk.ctx.mctx().infer_done.get(&e) {
        return Ok(ty);
    }
    let memo_key = (!chk.st.expr(e).has_fvar()).then(|| (chk.ctx.config().reduction_key(), e));
    if let Some(key) = memo_key
        && let Some(ty) = C::infer_memo(chk, key)
    {
        chk.ctx.mctx_mut().infer_done.insert(e, ty);
        return Ok(ty);
    }
    let r = k(chk)?;
    if !chk.st.expr(r).has_mvar() {
        chk.ctx.mctx_mut().infer_done.insert(e, r);
        if let Some(key) = memo_key {
            C::infer_memo_insert(chk, key, r);
        }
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
fn is_arrow_prop<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, n: usize, lv: Lv<'_>) -> LB {
    match chk.st.expr_view(e) {
        ExprView::Sort(u) if n == 0 => {
            let u = lv_level(chk, u, lv);
            let u = crate::inst_level(chk, u);
            LB::of(is_always_zero(chk, u))
        }
        ExprView::Pi(..) if n == 0 => LB::False,
        ExprView::Pi(_, _, b, _) => is_arrow_prop(chk, b, n - 1, lv),
        ExprView::Let(_, _, _, b, _) => is_arrow_prop(chk, b, n, lv),
        ExprView::MData(_, x) => is_arrow_prop(chk, x, n, lv),
        _ => LB::Undef,
    }
}

/// spec 027 FR20: the universe parameters of a constant's type and the levels they stand for,
/// through which `isPropQuick` and `isProofQuick` read the parts of the type they read (a sort's
/// level, a constant's levels: [`lv_level`]) as the type instantiated at those levels gives them
/// (`instantiateTypeLevelParams`), without building it: each resolution's candidates come at fresh
/// universe metavariables, and their unification asks `isProofQuick` of the instances, whose
/// types it built anew each time for the few parts it reads.
type Lv<'x> = Option<(&'x [NameId], &'x [LevelId])>;

/// The level `u` of a constant's type, its universe parameters replaced as `lv` says
/// (Meta's `Level.substParams`, as `instantiateLevelParams` does).
fn lv_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, u: LevelId, lv: Lv<'_>) -> LevelId {
    use slean_kernel::level::LevelOps as _;
    match lv {
        Some((ps, ls)) => chk.st.instantiate_level(u, ps, ls, C::META_LEVELS),
        None => u,
    }
}

/// `inferType f` for the constant `f`, read through `lv` ([`Lv`]), given to `k` as the constant's
/// own type with the universe parameters it reads through; `None` when `f` is no constant whose
/// levels `inferType` takes (its caller then asks `inferType`, which fails as Meta's does).
fn with_const_type<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    lv: Lv<'_>,
    k: impl FnOnce(&mut Checker<'_, C>, ExprId, Lv<'_>) -> R<T>,
) -> R<Option<T>> {
    let ExprView::Const(c, us) = chk.st.expr_view(f) else {
        return Ok(None);
    };
    if chk.ensure(c).is_err() {
        return Ok(None);
    }
    let Ok(info) = chk.get_const(c) else {
        return Ok(None);
    };
    let cv = info.cval();
    let mut ls: smallvec::SmallVec<[LevelId; 4]> = chk.st.levels(us).iter().copied().collect();
    if cv.level_params.len() != ls.len() {
        return Ok(None);
    }
    for l in ls.iter_mut() {
        *l = lv_level(chk, *l, lv);
    }
    let lv = (!ls.is_empty()).then_some((&cv.level_params[..], &ls[..]));
    k(chk, cv.ty, lv).map(Some)
}

/// `f`, a part of a constant's type read through `lv`, with its universe parameters instantiated
/// (where [`with_const_type`] does not read it: `inferType` reports why).
fn lv_inst<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, lv: Lv<'_>) -> ExprId {
    match lv {
        Some((ps, ls)) => chk.instantiate_level_params(e, ps, ls),
        None => e,
    }
}

/// `isPropQuickApp f n`
fn is_prop_quick_app<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    n: usize,
    lv: Lv<'_>,
) -> R<LB> {
    Ok(match chk.st.expr_view(f) {
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            if let Some(r) =
                with_const_type(chk, f, lv, |chk, t, lv| Ok(is_arrow_prop(chk, t, n, lv)))?
            {
                return Ok(r);
            }
            let f = lv_inst(chk, f, lv);
            let t = chk.infer(f)?;
            is_arrow_prop(chk, t, n, None)
        }
        ExprView::App(g, _) => return is_prop_quick_app(chk, g, n + 1, lv),
        ExprView::MData(_, x) => return is_prop_quick_app(chk, x, n, lv),
        ExprView::Let(_, _, _, b, _) => return is_prop_quick_app(chk, b, n, lv),
        ExprView::Lam(..) if n == 0 => LB::False,
        ExprView::Lam(_, _, b, _) => return is_prop_quick_app(chk, b, n - 1, lv),
        _ => LB::Undef,
    })
}

/// `isPropQuick e`
pub(crate) fn is_prop_quick<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<LB> {
    is_prop_quick_lv(chk, e, None)
}

/// [`is_prop_quick`] of `e`, a part of a constant's type read through `lv` ([`Lv`]).
fn is_prop_quick_lv<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, lv: Lv<'_>) -> R<LB> {
    Ok(match chk.st.expr_view(e) {
        ExprView::BVar(_) | ExprView::Proj(..) => LB::Undef,
        ExprView::NatSmall(_)
        | ExprView::NatBig(_)
        | ExprView::Str(_)
        | ExprView::Sort(_)
        | ExprView::Lam(..) => LB::False,
        ExprView::Let(_, _, _, b, _) | ExprView::Pi(_, _, b, _) | ExprView::MData(_, b) => {
            return is_prop_quick_lv(chk, b, lv);
        }
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            if let Some(r) =
                with_const_type(chk, e, lv, |chk, t, lv| Ok(is_arrow_prop(chk, t, 0, lv)))?
            {
                return Ok(r);
            }
            let e = lv_inst(chk, e, lv);
            let t = chk.infer(e)?;
            is_arrow_prop(chk, t, 0, None)
        }
        ExprView::App(..) => {
            let (f, nargs) = crate::app_head_arity(&chk.st, e);
            return is_prop_quick_app(chk, f, nargs, lv);
        }
    })
}

/// `isProp e`: `isPropQuick`, then the sort of `e`'s type.
pub(crate) fn is_prop<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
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
enum ArrowProp {
    No,
    Yes,
    Unknown,
    /// The result type is bound variable `idx` applied to `num_args` arguments.
    BVar(u32, usize),
}

/// `Level.isNeverZero`
fn is_never_zero<C: ArenaCtx>(chk: &Checker<'_, C>, u: LevelId) -> bool {
    use slean_term::LevelView as L;
    match chk.st.level_view(u) {
        L::Succ(_) => true,
        L::Max(a, b) => is_never_zero(chk, a) || is_never_zero(chk, b),
        L::IMax(_, b) => is_never_zero(chk, b),
        _ => false,
    }
}

/// `isArrowProposition'.checkProp e numArgs`
fn check_prop<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, n: usize, lv: Lv<'_>) -> ArrowProp {
    match chk.st.expr_view(e) {
        ExprView::Sort(u) if n == 0 => {
            let u = lv_level(chk, u, lv);
            if is_never_zero(chk, u) {
                ArrowProp::No
            } else if matches!(chk.st.level_view(u), slean_term::LevelView::Zero) {
                ArrowProp::Yes
            } else {
                ArrowProp::Unknown
            }
        }
        ExprView::Pi(_, _, b, _) if n > 0 => check_prop(chk, b, n - 1, lv),
        ExprView::MData(_, x) => check_prop(chk, x, n, lv),
        ExprView::App(f, a) => match chk.st.expr_view(f) {
            ExprView::Const(c, _) if c == C::static_name(chk, "outParam") => {
                check_prop(chk, a, n, lv)
            }
            _ => ArrowProp::Unknown,
        },
        _ => ArrowProp::Unknown,
    }
}

/// `isArrowProposition' type n`
fn is_arrow_proposition_aux<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    n: usize,
    lv: Lv<'_>,
) -> R<ArrowProp> {
    let process = |chk: &mut Checker<'_, C>, r: ArrowProp, t: ExprId| match r {
        ArrowProp::BVar(0, k) => check_prop(chk, t, k, lv),
        ArrowProp::BVar(i, k) => ArrowProp::BVar(i - 1, k),
        r => r,
    };
    match chk.st.expr_view(e) {
        ExprView::Pi(_, t, b, _) if n > 0 => {
            let r = is_arrow_proposition_aux(chk, b, n - 1, lv)?;
            Ok(process(chk, r, t))
        }
        ExprView::Let(_, t, _, b, _) => {
            let r = is_arrow_proposition_aux(chk, b, n, lv)?;
            Ok(process(chk, r, t))
        }
        ExprView::MData(_, x) => is_arrow_proposition_aux(chk, x, n, lv),
        ExprView::BVar(i) if n == 0 => Ok(ArrowProp::BVar(i, 0)),
        _ if n == 0 => {
            let (f, nargs) = crate::app_head_arity(&chk.st, e);
            if let ExprView::BVar(i) = chk.st.expr_view(f) {
                return Ok(ArrowProp::BVar(i, nargs));
            }
            Ok(match is_prop_quick_lv(chk, e, lv)? {
                LB::True => ArrowProp::Yes,
                LB::False => ArrowProp::No,
                LB::Undef => ArrowProp::Unknown,
            })
        }
        _ => Ok(ArrowProp::Unknown),
    }
}

/// `isArrowProposition type n`
fn is_arrow_proposition<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    n: usize,
    lv: Lv<'_>,
) -> R<LB> {
    Ok(match is_arrow_proposition_aux(chk, e, n, lv)? {
        ArrowProp::Yes => LB::True,
        ArrowProp::No => LB::False,
        _ => LB::Undef,
    })
}

/// `isProofQuickApp f n`
fn is_proof_quick_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId, n: usize) -> R<LB> {
    match chk.st.expr_view(f) {
        ExprView::Const(..) | ExprView::FVar(_) | ExprView::MVar(_) => {
            if let Some(r) = with_const_type(chk, f, None, |chk, t, lv| {
                is_arrow_proposition(chk, t, n, lv)
            })? {
                return Ok(r);
            }
            let t = chk.infer(f)?;
            is_arrow_proposition(chk, t, n, None)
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
            if let Some(r) = with_const_type(chk, e, None, |chk, t, lv| {
                is_arrow_proposition(chk, t, 0, lv)
            })? {
                return Ok(r);
            }
            let t = chk.infer(e)?;
            is_arrow_proposition(chk, t, 0, None)
        }
        ExprView::App(..) => {
            let f = chk.st.app_head(e);
            let n = chk.st.app_num_args(e);
            is_proof_quick_app(chk, f, n)
        }
    }
}
