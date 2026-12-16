//! Meta's `inferType` on the checker (Lean v4.36.0 `src/Lean/Meta/InferType.lean`; Copyright
//! (c) 2019 Microsoft Corporation, Apache 2.0): the types Meta compares and assigns, which the
//! kernel's inference builds differently. An application's type is instantiated with beta at
//! its bound-variable heads (`instantiateBetaRevRange`); a `∀`'s universe is folded with
//! `mkLevelIMax'` and normalized (`inferForallType`); a `fun`'s or `let`'s type is the
//! telescope's `mkForallFVars` (`inferLambdaType`: binder types head-beta reduced, `have`s
//! generalized, unused `let`s dropped); a projection's comes from its constructor's telescope
//! (`inferProjType`). Telescopes take fresh names from the generator.

use rustc_hash::FxHashMap;
use slean_kernel::{Checker, R};
use slean_term::decl::ConstantInfo;
use slean_term::{BinderInfo, ExprId, ExprView, LevelId, NameId, Terms as _, TermsMut as _};

use crate::{ArenaCtx, Transparency, beta_rev, decline};

/// `inferType e`: at `default` transparency.
pub fn infer_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Default;
    C::with_config(chk, cfg, |chk| infer(chk, e))
}

fn infer<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    match chk.st.expr_view(e) {
        ExprView::MData(_, x) => infer(chk, x),
        ExprView::App(..) => {
            let mut args = Vec::new();
            let f = chk.st.app_spine(e, &mut args);
            infer_app_type(chk, f, &args)
        }
        ExprView::Pi(..) => infer_forall_type(chk, e),
        ExprView::Lam(..) | ExprView::Let(..) => infer_lambda_type(chk, e),
        ExprView::Proj(sn, i, x) => infer_proj_type(chk, sn, i, x),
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
fn instantiate_beta_rev_range<C: ArenaCtx>(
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
                let mut rargs = Vec::new();
                let head = chk.st.app_spine(e, &mut rargs);
                if matches!(chk.st.expr_view(head), ExprView::BVar(_)) {
                    let h = self.visit(chk, head, offset);
                    let vargs: Vec<ExprId> =
                        rargs.iter().map(|&x| self.visit(chk, x, offset)).collect();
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

/// `getLevel type`: the universe of `type`'s sort.
pub(crate) fn get_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<LevelId> {
    let tt = infer(chk, ty)?;
    let tt = chk.whnf(tt)?;
    match chk.st.expr_view(tt) {
        ExprView::Sort(l) => Ok(l),
        ExprView::MVar(_) => decline("getLevel: would make a universe metavariable"),
        _ => decline("getLevel: type expected"),
    }
}

/// `inferForallType e`
fn infer_forall_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    // `forallTelescope`: a fresh free variable per binder.
    let mut xs = Vec::new();
    let mut t = e;
    while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t) {
        chk.ctx.mctx_mut().bump_fresh();
        let x = chk.mk_local_decl(n, d, bi);
        xs.push(x);
        t = chk.instantiate_body(b, x);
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
                chk.ctx.mctx_mut().bump_fresh();
                let x = chk.mk_local_decl(n, d, bi);
                xs.push(x);
                nondep.push(false);
                t = chk.instantiate_body(b, x);
            }
            ExprView::Let(n, ty, v, b, nd) => {
                chk.ctx.mctx_mut().bump_fresh();
                let x = chk.mk_let_decl(n, ty, v);
                xs.push(x);
                nondep.push(nd);
                t = chk.instantiate_body(b, x);
            }
            _ => break,
        }
    }
    let body = infer(chk, t)?;
    mk_forall_fvars(chk, &xs, &nondep, body)
}

/// `mkForallFVars xs e` (`usedOnly := false`, `usedLetOnly := true`,
/// `generalizeNondepLet := true`) over the checker's local declarations.
fn mk_forall_fvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    nondep: &[bool],
    e: ExprId,
) -> R<ExprId> {
    let mut r = chk.abstract_fvars(e, xs);
    for i in (0..xs.len()).rev() {
        let Some(d) = chk.local_decl(xs[i]) else {
            return decline("mkForallFVars: an unknown free variable");
        };
        match d.value {
            Some(v) if !nondep[i] => {
                if crate::assign::has_loose_bvar(chk, r, 0) {
                    let ty = chk.abstract_fvars(d.ty, &xs[..i]);
                    let v = chk.abstract_fvars(v, &xs[..i]);
                    r = chk.st.mk_let(d.name, ty, v, r, false);
                } else {
                    r = crate::assign::lower_loose_bvars(chk, r);
                }
            }
            _ => {
                let bi = if d.value.is_some() {
                    BinderInfo::Default
                } else {
                    d.bi
                };
                let ty = crate::assign::head_beta(chk, d.ty);
                let ty = chk.abstract_fvars(ty, &xs[..i]);
                r = chk.st.mk_pi(d.name, ty, r, bi);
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
    let mut sargs = Vec::new();
    let sf = chk.st.app_spine(st, &mut sargs);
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
    for i in 0..idx {
        ct = chk.whnf(ct)?;
        let ExprView::Pi(_, _, b, _) = chk.st.expr_view(ct) else {
            return decline("inferType: invalid projection");
        };
        ct = if chk.st.expr(b).loose_bvar_range() > 0 {
            let p = chk.st.mk_proj(sn, i, e);
            chk.instantiate_body(b, p)
        } else {
            b
        };
    }
    ct = chk.whnf(ct)?;
    let ExprView::Pi(_, d, _, _) = chk.st.expr_view(ct) else {
        return decline("inferType: invalid projection");
    };
    Ok(consume_type_annotations(chk, d))
}

/// `Expr.consumeTypeAnnotations`: the `optParam`, `autoParam`, `outParam` and `semiOutParam`
/// applications around `e` removed.
fn consume_type_annotations<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let two = [
        chk.st.mk_name_from_dotted("optParam"),
        chk.st.mk_name_from_dotted("autoParam"),
    ];
    let one = [
        chk.st.mk_name_from_dotted("outParam"),
        chk.st.mk_name_from_dotted("semiOutParam"),
    ];
    let mut e = e;
    loop {
        let mut args = Vec::new();
        let f = chk.st.app_spine(e, &mut args);
        let ExprView::Const(c, _) = chk.st.expr_view(f) else {
            return e;
        };
        if (args.len() == 2 && two.contains(&c)) || (args.len() == 1 && one.contains(&c)) {
            e = args[0];
        } else {
            return e;
        }
    }
}
