//! `mkCongrSimpCore?` (Lean/Meta/CongrTheorems.lean): the congruence theorem `simp` builds for a
//! function with no `congr_simp` constant to use (a free variable, or with `congrConsts` off),
//! its type and proof made in the arena.

use super::{
    CongrKind, R, SimpHost, contextual, decline, eq_q, get_level, infer_whnf_d, is_app_of,
    mk_const, mk_eq, mk_eq_refl, open_binder,
};
use crate::Checker;
use slean_term::{BinderInfo, ExprId, ExprView, NameId, NameView, Terms as _, TermsMut as _};

/// A congruence theorem (`CongrTheorem`): its type, its proof, and its arguments' kinds.
pub(super) struct AutoCongr {
    pub ty: ExprId,
    pub proof: ExprId,
    pub kinds: Vec<CongrKind>,
}

/// An entry of `mkCongrSimpCore?`'s `eqs` (`EqInfo`): the equation of an `eq` argument, or the
/// two instances of a `subsingletonInst` one.
#[derive(Clone, Copy)]
enum EqInfo {
    Hyp(ExprId),
    DecSubsingleton,
}

/// `mkCongrSimpCore? f info kinds` (`subsingletonInstImplicitRhs := true`): `mk?`, and where it
/// gives none with a cast-like kind, `mk?` again with those kinds `fixed`.
pub(super) fn mk_congr_simp_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    kinds: &[CongrKind],
) -> R<Option<AutoCongr>> {
    if let Some(t) = mk(chk, f, kinds)? {
        return Ok(Some(t));
    }
    if !kinds
        .iter()
        .any(|k| matches!(k, CongrKind::Cast | CongrKind::SubsingletonInst))
    {
        return Ok(None);
    }
    let fixed: Vec<CongrKind> = kinds
        .iter()
        .map(|&k| match k {
            CongrKind::Cast | CongrKind::SubsingletonInst => CongrKind::Fixed,
            k => k,
        })
        .collect();
    mk(chk, f, &fixed)
}

/// `mk? f info kinds`: the variables `lhss` of `f`'s type (`forallBoundedTelescope`, annotations
/// cleaned up), then per argument: an `eq` one's `rhs` (its variable's name, binder and type) and
/// `e_rhs : lhs = rhs`; a `fixed` one's `lhs`; a `cast` one's `lhs` cast (`mkCast`); a
/// `subsingletonInst` one's `lhs` made implicit (`withImplicitBinderInfos`) and an
/// instance-implicit `rhs`. The type `∀ hyps, f lhss = f rhss` (`mkForallFVars`) and its proof
/// (`mkProof`).
fn mk<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    kinds: &[CongrKind],
) -> R<Option<AutoCongr>> {
    let open = chk.ctx.mctx().open_locals.len();
    let mut implicit: Vec<(usize, BinderInfo)> = Vec::new();
    let r = (|| {
        let info = crate::funinfo::full_fun_info(chk, f, usize::MAX)?;
        let fty = crate::infer::infer_type(chk, f)?;
        let lhss = bounded_telescope(chk, fty, kinds.len())?;
        if lhss.len() != kinds.len() {
            return Ok(None);
        }
        let mut rhss: Vec<ExprId> = Vec::with_capacity(kinds.len());
        let mut eqs: Vec<Option<EqInfo>> = Vec::with_capacity(kinds.len());
        let mut hyps: Vec<ExprId> = Vec::new();
        for (i, &k) in kinds.iter().enumerate() {
            let lhs = lhss[i];
            hyps.push(lhs);
            match k {
                CongrKind::Eq => {
                    let d = chk.local_decl(lhs).expect("a telescope's variable");
                    let rhs = open_binder(chk, d.name, d.ty, d.bi)?;
                    let eq = mk_eq(chk, lhs, rhs)?;
                    let en = append_before(chk, d.name, "e_");
                    let e = open_binder(chk, en, eq, BinderInfo::Default)?;
                    rhss.push(rhs);
                    eqs.push(Some(EqInfo::Hyp(e)));
                    hyps.push(rhs);
                    hyps.push(e);
                }
                CongrKind::Fixed => {
                    rhss.push(lhs);
                    eqs.push(None);
                }
                CongrKind::Cast => {
                    let lty = crate::infer::infer_type(chk, lhs)?;
                    let rty = replace_fvars(chk, lty, &lhss[..rhss.len()], &rhss);
                    let deps = info.params.get(i).map_or(&[][..], |p| &p.back_deps[..]);
                    let rhs = mk_cast(chk, lhs, rty, deps, &eqs)?;
                    rhss.push(rhs);
                    eqs.push(None);
                }
                CongrKind::SubsingletonInst => {
                    // `withImplicitBinderInfos #[lhs]`
                    let ExprView::FVar(slean_term::FVarId(x)) = chk.st.expr_view(lhs) else {
                        unreachable!("a telescope's variable")
                    };
                    let x = x as usize;
                    implicit.push((x, chk.lctx[x].bi));
                    chk.lctx[x].bi = BinderInfo::Implicit;
                    let lty = crate::infer::infer_type(chk, lhs)?;
                    let rty = replace_fvars(chk, lty, &lhss[..rhss.len()], &rhss);
                    let n = chk.lctx[x].name;
                    let rhs = open_binder(chk, n, rty, BinderInfo::InstImplicit)?;
                    rhss.push(rhs);
                    eqs.push(Some(EqInfo::DecSubsingleton));
                    hyps.push(rhs);
                }
            }
        }
        let lhs = chk.st.mk_apps(f, &lhss);
        let rhs = chk.st.mk_apps(f, &rhss);
        let eq = mk_eq(chk, lhs, rhs)?;
        let ty = super::mk_forall_fvars(chk, &hyps, eq)?;
        let proof = mk_proof(chk, ty, kinds, 0)?;
        Ok(Some(AutoCongr {
            ty,
            proof,
            kinds: kinds.to_vec(),
        }))
    })();
    for (x, bi) in implicit.into_iter().rev() {
        chk.lctx[x].bi = bi;
    }
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `forallBoundedTelescope type n (cleanupAnnotations := true)`: up to `n` variables, the type
/// reduced (`whnf`) where it is not a `∀`, each domain's annotations cleaned up.
fn bounded_telescope<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    n: usize,
) -> R<Vec<ExprId>> {
    let mut xs = Vec::with_capacity(n);
    let mut t = ty;
    while xs.len() < n {
        match chk.st.expr_view(t) {
            ExprView::Pi(nm, d, b, bi) => {
                let d = crate::simp_arith::cleanup_annotations(chk, d);
                let x = open_binder(chk, nm, d, bi)?;
                t = chk.instantiate_rev(b, &[x]);
                xs.push(x);
            }
            _ => {
                let t2 = chk.whnf(t)?;
                if !matches!(chk.st.expr_view(t2), ExprView::Pi(..)) {
                    break;
                }
                t = t2;
            }
        }
    }
    Ok(xs)
}

/// `withNext type k` (`forallBoundedTelescope type (some 1) (cleanupAnnotations := true)`): the
/// first variable of a `∀` built by `mkForallFVars`, and the body.
fn with_next<C: SimpHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<(ExprId, ExprId)> {
    let xs = bounded_telescope(chk, ty, 1)?;
    let [x] = xs[..] else {
        return decline("simp: an automatically generated congruence theorem's type");
    };
    let ExprView::Pi(_, _, b, _) = chk.st.expr_view(ty) else {
        return decline("simp: an automatically generated congruence theorem's type");
    };
    Ok((x, chk.instantiate_rev(b, &[x])))
}

/// `e.replaceFVars xs vs`: `(e.abstract xs).instantiateRev vs`.
fn replace_fvars<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    xs: &[ExprId],
    vs: &[ExprId],
) -> ExprId {
    let a = chk.abstract_fvars(e, xs);
    chk.instantiate_rev(a, vs)
}

/// `n.appendBefore pre` (Init/Meta/Defs.lean), through `Name.modifyBase`: a name with macro
/// scopes (`a._@.M._hyg.3`, `hasMacroScopes`) changes its base only (`e_a._@.M._hyg.3`), as
/// `extractMacroScopes` takes the scopes off and `MacroScopesView.review` puts them back.
fn append_before<C: SimpHost>(chk: &mut Checker<'_, C>, n: NameId, pre: &str) -> NameId {
    enum Part {
        Str(String),
        Num(u64),
    }
    // The components from `_@` (the last one, `eraseMacroScopes`) to the end.
    let mut scopes = Vec::new();
    let mut base = n;
    if has_macro_scopes(chk, n) {
        loop {
            match chk.st.name_view(base) {
                NameView::Num(p, k) => {
                    scopes.push(Part::Num(k));
                    base = p;
                }
                NameView::Str(p, s) => {
                    let s = chk.st.str(s).to_string();
                    let marker = s == "_@";
                    scopes.push(Part::Str(s));
                    base = p;
                    if marker {
                        break;
                    }
                }
                NameView::Anonymous => break,
            }
        }
    }
    let mut r = match chk.st.name_view(base) {
        NameView::Str(p, s) => {
            let s = format!("{pre}{}", chk.st.str(s));
            chk.st.mk_name_str(p, &s)
        }
        NameView::Num(p, k) => {
            let p = chk.st.mk_name_str(p, pre);
            chk.st.mk_name_num(p, k)
        }
        NameView::Anonymous => chk.st.mk_name_str(NameId::ANONYMOUS, pre),
    };
    for part in scopes.iter().rev() {
        r = match part {
            Part::Str(s) => chk.st.mk_name_str(r, s),
            Part::Num(k) => chk.st.mk_name_num(r, *k),
        };
    }
    r
}

/// `Name.hasMacroScopes` (Init/Prelude.lean): the last string component is `_hyg`.
fn has_macro_scopes<C: SimpHost>(chk: &Checker<'_, C>, n: NameId) -> bool {
    let mut n = n;
    loop {
        match chk.st.name_view(n) {
            NameView::Num(p, _) => n = p,
            NameView::Str(_, s) => return chk.st.str(s) == "_hyg",
            NameView::Anonymous => return false,
        }
    }
}

/// `mkCast fvarId type deps eqs`: with no equation among `deps` the variable itself; else, for
/// each equation `e : lhs = rhs` in turn, a `substCore (symm := true)` of the goal, whose type is
/// `type` with the earlier equations' `rhs` replaced by their `lhs` (no other variable after `rhs`
/// depending on `rhs` or `e`, so `revert` takes just those two): `revert`/`introNP`/`Eq.ndrec`/
/// `clear` leave, instantiated, `@Eq.ndrec α lhs (fun rhs => goal) inner rhs e`, the innermost goal
/// the variable itself; where the goal depends on `e` (`depElim`), `@Eq.rec α lhs
/// (fun rhs e => goal) inner rhs e`, `inner`'s goal with `e := Eq.refl lhs`. An instance's
/// equation (`decSubsingleton`) declines.
fn mk_cast<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    x: ExprId,
    ty: ExprId,
    deps: &[u32],
    eqs: &[Option<EqInfo>],
) -> R<ExprId> {
    let mut hyps = Vec::new();
    for &j in deps {
        match eqs.get(j as usize).copied().flatten() {
            None => {}
            Some(EqInfo::Hyp(e)) => hyps.push(e),
            Some(EqInfo::DecSubsingleton) => {
                return decline(
                    "simp: an automatically generated congruence theorem's cast through an instance",
                );
            }
        }
    }
    // Each step's goal, the variable it eliminates and whether the goal depends on the equation
    // (`depElim`), outermost first.
    let mut steps: Vec<(ExprId, ExprId, bool)> = Vec::with_capacity(hyps.len());
    let mut goal = ty;
    for &e in &hyps {
        let ety = chk.local_decl(e).expect("an equation's variable").ty;
        let Some((_, lhs, rhs)) = eq_q(chk, ety) else {
            return decline("simp: an automatically generated congruence theorem's equation");
        };
        let dep = contextual::contains_fvar(chk, goal, e);
        reverts_only(chk, rhs, e)?;
        steps.push((goal, rhs, dep));
        // `type.replaceFVar a b`, then (`depElim`) `.replaceFVar h (← mkEqRefl b)`
        goal = replace_fvars(chk, goal, &[rhs], &[lhs]);
        if dep {
            let refl = mk_eq_refl(chk, lhs)?;
            goal = replace_fvars(chk, goal, &[e], &[refl]);
        }
    }
    let mut t = x;
    for (&e, &(goal, rhs, dep)) in hyps.iter().zip(&steps).rev() {
        // `symm := true`: the major premise is the equation itself; `depElim` abstracts it too
        // (`mkEqRec (← mkLambdaFVars #[a, h] type)`), else `mkEqNDRec (← mkLambdaFVars #[a] type)`.
        t = if dep {
            let motive = super::mk_lambda_fvars(chk, &[rhs, e], goal, false)?;
            mk_eq_rec(chk, motive, t, e)?
        } else {
            let motive = super::mk_lambda_fvars(chk, &[rhs], goal, false)?;
            mk_eq_ndrec(chk, motive, t, e)?
        };
    }
    Ok(t)
}

/// `revert #[rhs, e]` takes just those two: the variables after `rhs` (in the context's order),
/// but `e`, depend on neither.
fn reverts_only<C: SimpHost>(chk: &mut Checker<'_, C>, rhs: ExprId, e: ExprId) -> R<()> {
    let locals = chk.ctx.mctx().open_locals.clone();
    let rhs_code = crate::assign::lctx_code(chk, rhs).expect("a variable");
    let mut after = false;
    for c in locals {
        if c == rhs_code {
            after = true;
            continue;
        }
        if !after {
            continue;
        }
        let v = crate::assign::of_lctx_code(chk, c);
        if v == e {
            continue;
        }
        let vty = chk.local_decl(v).expect("a variable").ty;
        if contextual::contains_fvar(chk, vty, rhs) || contextual::contains_fvar(chk, vty, e) {
            return decline(
                "simp: an automatically generated congruence theorem's cast reverts more",
            );
        }
    }
    Ok(())
}

/// `mkProof type kinds` from argument `i`: per `fixed` or `cast` argument a `fun lhs`; per `eq`
/// one `fun lhs rhs heq` over `Eq.rec` at the motive `fun rhs heq => type` of the proof for the
/// body with `rhs := lhs`, `heq := Eq.refl lhs`; per `subsingletonInst` one `fun lhs rhs` over
/// `Eq.ndrec` at the motive `fun rhs => type` of the proof for the body with `rhs := lhs`, along
/// `Subsingleton.elim lhs rhs`; at the end `Eq.refl` of the equation's left-hand side.
fn mk_proof<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    kinds: &[CongrKind],
    i: usize,
) -> R<ExprId> {
    if i == kinds.len() {
        let Some((_, lhs, _)) = eq_q(chk, ty) else {
            return decline("simp: an automatically generated congruence theorem's type");
        };
        return mk_eq_refl(chk, lhs);
    }
    let open = chk.ctx.mctx().open_locals.len();
    let r = (|| {
        let (lhs, ty1) = with_next(chk, ty)?;
        match kinds[i] {
            CongrKind::Fixed | CongrKind::Cast => {
                let p = mk_proof(chk, ty1, kinds, i + 1)?;
                super::mk_lambda_fvars(chk, &[lhs], p, false)
            }
            CongrKind::Eq => {
                // `type.bindingBody!.bindingBody!.instantiate #[← mkEqRefl lhs, lhs]`
                let refl = mk_eq_refl(chk, lhs)?;
                let ExprView::Pi(_, _, b1, _) = chk.st.expr_view(ty1) else {
                    return decline("simp: an automatically generated congruence theorem's type");
                };
                let ExprView::Pi(_, _, b2, _) = chk.st.expr_view(b1) else {
                    return decline("simp: an automatically generated congruence theorem's type");
                };
                let ty_sub = chk.instantiate_rev(b2, &[lhs, refl]);
                let (rhs, ty2) = with_next(chk, ty1)?;
                let (heq, ty3) = with_next(chk, ty2)?;
                let motive = super::mk_lambda_fvars(chk, &[rhs, heq], ty3, false)?;
                let sub = mk_proof(chk, ty_sub, kinds, i + 1)?;
                let p = mk_eq_rec(chk, motive, sub, heq)?;
                super::mk_lambda_fvars(chk, &[lhs, rhs, heq], p, false)
            }
            CongrKind::SubsingletonInst => {
                // `type.bindingBody!.instantiate #[lhs]`
                let ExprView::Pi(_, _, b1, _) = chk.st.expr_view(ty1) else {
                    return decline("simp: an automatically generated congruence theorem's type");
                };
                let ty_sub = chk.instantiate_rev(b1, &[lhs]);
                let (rhs, ty2) = with_next(chk, ty1)?;
                let motive = super::mk_lambda_fvars(chk, &[rhs], ty2, false)?;
                let sub = mk_proof(chk, ty_sub, kinds, i + 1)?;
                let heq = mk_subsingleton_elim(chk, lhs, rhs)?;
                let p = mk_eq_ndrec(chk, motive, sub, heq)?;
                super::mk_lambda_fvars(chk, &[lhs, rhs], p, false)
            }
        }
    })();
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `mkAppM ``Subsingleton.elim #[a, b]`: `@Subsingleton.elim α inst a b` at `a`'s type, its
/// instance resolved, `b`'s type checked against it (`isDefEq`).
fn mk_subsingleton_elim<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    let alpha = crate::infer::infer_type(chk, a)?;
    let u = get_level(chk, alpha)?;
    let cls = mk_const(chk, "Subsingleton", &[u]);
    let cls = chk.st.mk_app(cls, alpha);
    let Some(inst) = C::simp_synth_instance(chk, cls)? else {
        return decline("simp: Subsingleton.elim without an instance");
    };
    let bty = crate::infer::infer_type(chk, b)?;
    if !crate::defeq::is_def_eq(chk, bty, alpha)? {
        return decline("simp: Subsingleton.elim's arguments");
    }
    let k = mk_const(chk, "Subsingleton.elim", &[u]);
    Ok(chk.st.mk_apps(k, &[alpha, inst, a, b]))
}

/// `mkEqNDRec motive h₁ h₂` (Lean/Meta/AppBuilder.lean): `h₁` where `h₂` is an `Eq.refl`, else
/// `@Eq.ndrec α a motive h₁ b h₂` at the motive's sort (`infer`: `inferType`, `whnfD`).
pub(super) fn mk_eq_ndrec<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    motive: ExprId,
    h1: ExprId,
    h2: ExprId,
) -> R<ExprId> {
    mk_eq_rec_core(chk, motive, h1, h2, false)
}

/// `mkEqRec motive h₁ h₂` (Lean/Meta/AppBuilder.lean): as [`mk_eq_ndrec`], for a motive of two
/// arguments, `Eq.rec`.
fn mk_eq_rec<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    motive: ExprId,
    h1: ExprId,
    h2: ExprId,
) -> R<ExprId> {
    mk_eq_rec_core(chk, motive, h1, h2, true)
}

fn mk_eq_rec_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    motive: ExprId,
    h1: ExprId,
    h2: ExprId,
    dep: bool,
) -> R<ExprId> {
    if is_app_of(chk, h2, "Eq.refl") {
        return Ok(h1);
    }
    let hty = infer_whnf_d(chk, h2)?;
    let Some((alpha, a, b)) = eq_q(chk, hty) else {
        return decline("simp: mkEqNDRec of a proof that is not an equation");
    };
    let u2 = get_level(chk, alpha)?;
    let mty = infer_whnf_d(chk, motive)?;
    let ExprView::Pi(_, _, mut body, _) = chk.st.expr_view(mty) else {
        return decline("simp: mkEqNDRec's motive");
    };
    if dep {
        let ExprView::Pi(_, _, b2, _) = chk.st.expr_view(body) else {
            return decline("simp: mkEqRec's motive");
        };
        body = b2;
    }
    let ExprView::Sort(u1) = chk.st.expr_view(body) else {
        return decline("simp: mkEqNDRec's motive");
    };
    let k = mk_const(chk, if dep { "Eq.rec" } else { "Eq.ndrec" }, &[u1, u2]);
    Ok(chk.st.mk_apps(k, &[alpha, a, motive, h1, b, h2]))
}
