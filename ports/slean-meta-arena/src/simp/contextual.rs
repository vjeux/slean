//! `simp +contextual`'s local hypotheses as simp theorems: Lean/Meta/Tactic/Simp/Main.lean's
//! `withNewLemmas`, through SimpTheorems.lean's `SimpTheoremsArray.addTheorem` (`SimpTheorems.add`,
//! `mkSimpTheoremFromExpr`, `preprocessProof`, `preprocess`, `mkSimpTheoremCore`,
//! `mkSimpTheoremKeys`, `isPerm`) and DiscrTree/Main.lean's `mkPath` with `noIndexAtArgs`
//! (Lean v4.36.0, Copyright Microsoft Corporation, Apache 2.0).

use super::{
    LOCAL_ORIGIN, OriginRef, Simp, SimpHost, SimpThm, ThmRef, eq_q, is_app_of_arity, mk_app_m,
    mk_const, name, spine, with_cfg,
};
use crate::Checker;
use crate::discr::{Key, LitKey};
use crate::{Transparency, decline};
use slean_kernel::R;
use slean_term::{BigUint, DataValue, ExprId, ExprView, NameId, Terms as _, TermsMut as _};

/// `SimpTheoremsArray.addTheorem (.fvar x) x (config := ctx.indexConfig)`: the theorems of the
/// proof `x` (`preprocessProof`, then `mkSimpTheoremCore` with `noIndexAtArgs`) inserted into the
/// first `SimpTheorems`' `post` tree, in order.
pub(super) fn add_theorems<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    x: ExprId,
) -> R<()> {
    let origin = OriginRef(LOCAL_ORIGIN | s.local_origins.len() as u32);
    let ngen = match chk.st.expr_view(x) {
        ExprView::FVar(slean_term::FVarId(k)) => chk.ctx.mctx().fvar_ngen.get(&k).copied(),
        _ => None,
    };
    s.local_origins.push((ngen, x));
    // `withConfigWithKey config <| withReducible`
    let mut cfg = s.index_cfg;
    cfg.transparency = Transparency::Reducible;
    with_cfg(chk, cfg, |chk| {
        let ty = crate::infer::infer_type(chk, x)?;
        for val in preprocess(chk, x, ty)? {
            let (keys, perm) = keys_and_perm(chk, val)?;
            let k = s.local_thms.len() as u32;
            s.overlay.insert(&keys, k);
            s.local_thms.push((
                keys,
                SimpThm {
                    thm: ThmRef(k),
                    level_params: Vec::new(),
                    // `eval_prio default`
                    priority: 1000,
                    perm,
                    // `isRflProof`/`isBackwardRflProof`: a proof built from a variable is neither.
                    rfl: false,
                    backward_rfl: false,
                    origin,
                    proof: Some(val),
                },
            ));
        }
        Ok(())
    })
}

/// `preprocess e type (inv := false) (isGlobal := false)`'s proofs: under `∀`s
/// (`forallTelescopeReducing`, abstracted again by `mkLambdaFVars`), an equation as it is, an
/// `Iff` through `propext`, `a ≠ b` and `¬ p` to `False` (`Bool.of_not_eq_true`/`_false` for a
/// boolean equation), a conjunction's two sides (`And`'s projections), anything else to `True`.
fn preprocess<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, ty: ExprId) -> R<Vec<ExprId>> {
    let ty = chk.whnf(ty)?;
    if matches!(chk.st.expr_view(ty), ExprView::Pi(..)) {
        let open = chk.ctx.mctx().open_locals.len();
        let r = crate::synth::telescope_reducing(chk, ty, false, |chk, xs, body| {
            for &x in xs {
                let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
                chk.ctx.mctx_mut().open_locals.push(c);
            }
            let ex = chk.st.mk_apps(e, xs);
            let mut out = Vec::new();
            for val in preprocess(chk, ex, body)? {
                out.push(super::mk_lambda_fvars(chk, xs, val, false)?);
            }
            Ok(out)
        });
        chk.ctx.mctx_mut().open_locals.truncate(open);
        return r;
    }
    if eq_q(chk, ty).is_some() {
        return Ok(vec![e]);
    }
    if is_app_of_arity(chk, ty, "Iff", 2) {
        return Ok(vec![mk_app_m(chk, "propext", &[e])?]);
    }
    if is_app_of_arity(chk, ty, "Ne", 3) {
        let rhs = spine(chk, ty).1[2];
        return Ok(vec![of_not_eq(chk, e, rhs)?]);
    }
    if is_app_of_arity(chk, ty, "Not", 1) {
        let p = spine(chk, ty).1[0];
        if let Some((_, _, rhs)) = eq_q(chk, p) {
            return Ok(vec![of_not_eq(chk, e, rhs)?]);
        }
        return Ok(vec![mk_eq_false(chk, e)?]);
    }
    if is_app_of_arity(chk, ty, "And", 2) {
        let a = spine(chk, ty).1;
        let and = name(chk, "And");
        let e1 = chk.st.mk_proj(and, 0, e);
        let e2 = chk.st.mk_proj(and, 1, e);
        let mut out = preprocess(chk, e1, a[0])?;
        out.extend(preprocess(chk, e2, a[1])?);
        return Ok(out);
    }
    // `mkEqTrue e`
    if let Some(a) = crate::simp_arith::match_app_meta(chk, e, "of_eq_true", 2) {
        return Ok(vec![a[1]]);
    }
    let t = crate::infer::infer_type(chk, e)?;
    let eq_true = mk_const(chk, "eq_true", &[]);
    Ok(vec![chk.st.mk_apps(eq_true, &[t, e])])
}

/// The proof `e` of `lhs ≠ rhs` (or `¬ lhs = rhs`) as a theorem: `Bool.of_not_eq_true e` and
/// `Bool.of_not_eq_false e` for a boolean `rhs`, `mkEqFalse e` otherwise.
fn of_not_eq<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, rhs: ExprId) -> R<ExprId> {
    let bool_true = name(chk, "Bool.true");
    let bool_false = name(chk, "Bool.false");
    match chk.st.expr_view(rhs) {
        ExprView::Const(c, _) if c == bool_true => mk_app_m(chk, "Bool.of_not_eq_true", &[e]),
        ExprView::Const(c, _) if c == bool_false => mk_app_m(chk, "Bool.of_not_eq_false", &[e]),
        _ => mk_eq_false(chk, e),
    }
}

/// `mkEqFalse h`: `of_eq_false _ h` gives `h` back, else `mkAppM ``eq_false #[h]`.
fn mk_eq_false<C: SimpHost>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    if let Some(a) = crate::simp_arith::match_app_meta(chk, h, "of_eq_false", 2) {
        return Ok(a[1]);
    }
    mk_app_m(chk, "eq_false", &[h])
}

/// `mkSimpTheoremKeys (← instantiateMVars (← inferType val)) (noIndexAtArgs := true)`: under
/// `withNewMCtxDepth`, the type's `∀`s as metavariables (`forallMetaTelescopeReducing`), its
/// equation (`whnfR`), and `mkPath lhs` with `isPerm lhs rhs`.
fn keys_and_perm<C: SimpHost>(chk: &mut Checker<'_, C>, val: ExprId) -> R<(Vec<Key>, bool)> {
    let ty = crate::infer::infer_type(chk, val)?;
    let ty = crate::inst(chk, ty);
    crate::with_new_mctx_depth(chk, |chk| {
        let (_, _, ty) = super::forall_meta_telescope_reducing(chk, ty, false)?;
        let ty = chk.whnf(ty)?;
        let Some((_, lhs, rhs)) = eq_q(chk, ty) else {
            return decline("simp: a contextual hypothesis that is not an equation");
        };
        let keys = mk_path(chk, lhs)?;
        let perm = is_perm(chk, lhs, rhs)?;
        Ok((keys, perm))
    })
}

/// `mkPath lhs (noIndexAtArgs := true)` (at reducible transparency, `mkPathAux`): each term of
/// the work list keyed (`pushArgs`: `reduceDT`, the head's key; the root's with `root := true`),
/// a star for each of its arguments (`pushWildcards`), for a projection its structure keyed next
/// (no-indexed, a star, when the structure is a class: an instance), and for an arrow its domain.
fn mk_path<C: SimpHost>(chk: &mut Checker<'_, C>, lhs: ExprId) -> R<Vec<Key>> {
    // The work list: a term, whether it is the root, whether it is no-indexed.
    let mut todo = vec![(lhs, true, false)];
    let mut keys = Vec::new();
    while let Some((x, root, noindex)) = todo.pop() {
        if noindex || has_noindex_annotation(chk, x) {
            keys.push(Key::Star);
            continue;
        }
        let e = crate::discr::reduce_dt(chk, x, root)?;
        let (f, args) = spine(chk, e);
        let nargs = args.len() as u32;
        // Below the root, a constant's application that is a numeral is its literal, and an
        // offset a star (`toNatLit?`, `shouldAddAsStar`).
        if !root && let ExprView::Const(c, _) = chk.st.expr_view(f) {
            if let Some(v) = crate::discr::to_nat_lit(chk, e) {
                keys.push(Key::Lit(LitKey::Nat(v)));
                continue;
            }
            if crate::discr::should_add_as_star(chk, c, e)? {
                keys.push(Key::Star);
                continue;
            }
        }
        let key = match chk.st.expr_view(f) {
            ExprView::NatSmall(v) => Key::Lit(LitKey::Nat(BigUint::from(v))),
            ExprView::NatBig(n) => Key::Lit(LitKey::Nat(chk.st.nat(n).clone())),
            ExprView::Str(st) => Key::Lit(LitKey::Str(st)),
            ExprView::Const(c, _) => Key::Const(c, nargs),
            ExprView::FVar(_) => Key::FVar(f, nargs),
            // `mvarId.isReadOnlyOrSyntheticOpaque`: `.other`, else `.star`.
            ExprView::MVar(_) => {
                if crate::is_assignable(chk, f) {
                    Key::Star
                } else {
                    Key::Other
                }
            }
            ExprView::Proj(s, i, a) => {
                // `todo.push a`, below the arguments' stars: keyed after them.
                todo.push((a, false, C::is_class(chk, s)));
                Key::Proj(s, i, nargs)
            }
            // `.arrow`, its domain keyed next.
            ExprView::Pi(_, d, _, _) => {
                todo.push((d, false, false));
                Key::Arrow
            }
            _ => Key::Other,
        };
        // A literal's key has no arguments; the others' arguments are stars.
        let stars = match key {
            Key::Const(..) | Key::FVar(..) | Key::Proj(..) => nargs as usize,
            _ => 0,
        };
        keys.push(key);
        keys.extend(std::iter::repeat_n(Key::Star, stars));
    }
    Ok(keys)
}

/// `hasNoindexAnnotation e`: metadata holding `noindex := true` alone (`annotation?`).
fn has_noindex_annotation<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let ExprView::MData(m, _) = chk.st.expr_view(e) else {
        return false;
    };
    let noindex = name(chk, "noindex");
    matches!(&chk.st.mdata(m).0[..], [(k, DataValue::Bool(true))] if *k == noindex)
}

/// `isPerm lhs rhs`: the same shape, two metavariables `isDefEq` (which may assign them), binders
/// entered (`withLocalDeclD`), other leaves equal.
fn is_perm<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    match (chk.st.expr_view(a), chk.st.expr_view(b)) {
        (ExprView::App(f1, a1), ExprView::App(f2, a2)) => {
            Ok(is_perm(chk, f1, f2)? && is_perm(chk, a1, a2)?)
        }
        (ExprView::MData(_, x), _) => is_perm(chk, x, b),
        (_, ExprView::MData(_, y)) => is_perm(chk, a, y),
        (ExprView::MVar(_), ExprView::MVar(_)) => crate::defeq::is_def_eq(chk, a, b),
        (ExprView::Pi(n, d1, b1, _), ExprView::Pi(_, d2, b2, _))
        | (ExprView::Lam(n, d1, b1, _), ExprView::Lam(_, d2, b2, _)) => {
            Ok(is_perm(chk, d1, d2)? && is_perm_under(chk, n, d1, None, b1, b2)?)
        }
        (ExprView::Let(n, t1, v1, b1, _), ExprView::Let(_, t2, v2, b2, _)) => {
            Ok(is_perm(chk, t1, t2)?
                && is_perm(chk, v1, v2)?
                && is_perm_under(chk, n, t1, Some(v1), b1, b2)?)
        }
        (ExprView::Proj(_, i1, x1), ExprView::Proj(_, i2, x2)) => {
            Ok(i1 == i2 && is_perm(chk, x1, x2)?)
        }
        _ => Ok(a == b),
    }
}

/// [`is_perm`] of the bodies `b1` and `b2` under a variable of type `ty` (`withLocalDeclD`), of
/// value `value` for a `let`'s (`withLetDecl`).
fn is_perm_under<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    ty: ExprId,
    value: Option<ExprId>,
    b1: ExprId,
    b2: ExprId,
) -> R<bool> {
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| {
        let x = super::fresh_local(chk, n, ty, slean_term::BinderInfo::Default, value);
        let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
        chk.ctx.mctx_mut().open_locals.push(c);
        crate::synth::with_new_local_instances(chk, &[x], 0)?;
        let t1 = chk.instantiate_body(b1, x);
        let t2 = chk.instantiate_body(b2, x);
        is_perm(chk, t1, t2)
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `e.containsFVar x`
pub(super) fn contains_fvar<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId, x: ExprId) -> bool {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![e];
    while let Some(y) = todo.pop() {
        if y == x {
            return true;
        }
        if !chk.st.expr(y).has_fvar() || !seen.insert(y) {
            continue;
        }
        match chk.st.expr_view(y) {
            ExprView::App(f, a) => {
                todo.push(f);
                todo.push(a);
            }
            ExprView::Pi(_, d, b, _) | ExprView::Lam(_, d, b, _) => {
                todo.push(d);
                todo.push(b);
            }
            ExprView::Let(_, t, v, b, _) => {
                todo.push(t);
                todo.push(v);
                todo.push(b);
            }
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => todo.push(b),
            _ => {}
        }
    }
    false
}
