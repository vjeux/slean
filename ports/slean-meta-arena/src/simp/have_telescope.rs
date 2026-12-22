//! `simpHaveTelescope` for `simpLet`: Lean/Meta/HaveTelescope.lean's `getHaveTelescopeInfo`,
//! `HaveTelescopeInfo.computeFixedUsed`, `simpHaveTelescopeAux` and `SimpHaveResult.toResult`, and
//! Simp/Main.lean's adapter (Lean v4.36.0, Copyright Lean FRO, LLC, Apache 2.0). A `have`
//! telescope is simplified at once, its terms kept with loose bound variables as Lean keeps them,
//! with Lean's proof: the `have_*'` theorems in `(fun x => b) v` form, under two type hints.

use super::{Res, Simp, SimpHost, dsimp, get_proof, mk_const, simp, with_new_lemmas};
use crate::Checker;
use crate::trace::{Class, message, msg};
use rustc_hash::FxHashSet;
use slean_kernel::R;
use slean_term::{ExprId, ExprView, LevelId, NameId, Terms as _, TermsMut as _};

/// `HaveInfo`: one `have` of the telescope.
struct HaveInfo {
    /// `typeBackDeps`: the earlier `have`s its type names.
    type_back_deps: FxHashSet<usize>,
    /// `valueBackDeps`: the earlier `have`s its value names.
    value_back_deps: FxHashSet<usize>,
    /// `decl.toExpr`: its variable.
    x: ExprId,
    /// `decl.value`: its value over the earlier `have`s' variables.
    value: ExprId,
    /// `level`: the universe of its type.
    level: LevelId,
}

/// `HaveTelescopeInfo`
struct HaveTelescopeInfo {
    haves: Vec<HaveInfo>,
    /// `bodyDeps`: the `have`s the body names.
    body_deps: FxHashSet<usize>,
    /// `bodyTypeDeps`: the `have`s the body's type names (the fixed ones).
    body_type_deps: FxHashSet<usize>,
    /// `body`: over the `have`s' variables.
    body: ExprId,
    /// `bodyType`
    body_type: ExprId,
    /// `level`: the universe of the body's type.
    level: LevelId,
}

/// `getBackDeps a`: the `have`s (of the `n` entered) the loose bound variables of `a` stand for.
fn back_deps<C: SimpHost>(chk: &Checker<'_, C>, a: ExprId, n: usize) -> FxHashSet<usize> {
    let mut out = FxHashSet::default();
    let mut seen = FxHashSet::default();
    let mut stack = vec![(a, 0u32)];
    while let Some((e, off)) = stack.pop() {
        if chk.st.expr(e).loose_bvar_range() <= off || !seen.insert((e, off)) {
            continue;
        }
        match chk.st.expr_view(e) {
            ExprView::BVar(i) => {
                if let Some(k) = n.checked_sub(i as usize - off as usize + 1) {
                    out.insert(k);
                }
            }
            ExprView::App(f, x) => stack.extend([(f, off), (x, off)]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                stack.extend([(t, off), (b, off + 1)])
            }
            ExprView::Let(_, t, v, b, _) => stack.extend([(t, off), (v, off), (b, off + 1)]),
            ExprView::MData(_, x) | ExprView::Proj(_, _, x) => stack.push((x, off)),
            _ => {}
        }
    }
    out
}

/// `(collectFVars {} e).fvarSet`
fn fvar_set<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId) -> FxHashSet<ExprId> {
    let mut out = FxHashSet::default();
    let mut seen = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(_) => {
                out.insert(x);
            }
            ExprView::App(f, a) => stack.extend([f, a]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([t, b]),
            ExprView::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => stack.push(y),
            _ => {}
        }
    }
    out
}

/// `getHaveTelescopeInfo e`: each `have`'s variable declared (`mkFreshFVarId`, its declaration in
/// the local context the body's type is inferred in; entered later, `withExistingLocalDecls`).
/// A `have`'s variable is declared without its value, which `LocalDecl.value?` does not show for
/// a nondependent `let`.
fn get_have_telescope_info<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<HaveTelescopeInfo> {
    let mut haves = Vec::new();
    let mut fvars: Vec<ExprId> = Vec::new();
    let mut t = e;
    while let ExprView::Let(n, ty, v, b, true) = chk.st.expr_view(t) {
        let type_back_deps = back_deps(chk, ty, haves.len());
        let value_back_deps = back_deps(chk, v, haves.len());
        let ty = chk.instantiate_rev(ty, &fvars);
        let value = chk.instantiate_rev(v, &fvars);
        let level = crate::infer::get_level(chk, ty)?;
        let x = super::fresh_local(chk, n, ty, slean_term::BinderInfo::Default, None);
        haves.push(HaveInfo {
            type_back_deps,
            value_back_deps,
            x,
            value,
            level,
        });
        fvars.push(x);
        t = b;
    }
    let body_deps = back_deps(chk, t, haves.len());
    let body = chk.instantiate_rev(t, &fvars);
    let body_type = crate::infer::infer_type(chk, body)?;
    let level = crate::infer::get_level(chk, body_type)?;
    let in_type = fvar_set(chk, body_type);
    let body_type_deps = (0..fvars.len())
        .filter(|&i| in_type.contains(&fvars[i]))
        .collect();
    Ok(HaveTelescopeInfo {
        haves,
        body_deps,
        body_type_deps,
        body,
        body_type,
        level,
    })
}

/// `HaveTelescopeInfo.computeFixedUsed info keepUnused`: the fixed `have`s, and the used ones
/// (none computed under `keepUnused`: each is used).
fn compute_fixed_used(info: &HaveTelescopeInfo, keep_unused: bool) -> (Vec<bool>, Vec<bool>) {
    let go = |init: &FxHashSet<usize>| {
        let n = info.haves.len();
        let mut used = vec![false; n];
        for &i in init {
            used[i] = true;
        }
        for idx in (0..n).rev() {
            if used[idx] {
                for &j in info.haves[idx]
                    .type_back_deps
                    .iter()
                    .chain(&info.haves[idx].value_back_deps)
                {
                    used[j] = true;
                }
            }
        }
        used
    };
    let fixed = go(&info.body_type_deps);
    if keep_unused {
        (fixed, Vec::new())
    } else {
        (fixed, go(&info.body_deps))
    }
}

/// `SimpHaveResult`: the terms with the loose bound variables of the `have`s entered.
struct SimpHaveResult {
    /// `expr`: the simplified telescope in `(fun x => b) v` form.
    expr: ExprId,
    /// `exprType`
    expr_type: ExprId,
    /// `exprInit`: the telescope in `(fun x => b) v` form.
    expr_init: ExprId,
    /// `exprResult`: `expr` in `have x := v; b` form.
    expr_result: ExprId,
    /// `proof`
    proof: ExprId,
    /// `modified`
    modified: bool,
}

/// The telescope's parts the steps share.
struct Telescope<'i> {
    info: &'i HaveTelescopeInfo,
    fixed: Vec<bool>,
    used: Vec<bool>,
}

/// `withExistingLocalDecls [decl] <| MonadSimp.withNewLemmas #[x] k`: `x` entered (in the local
/// context of the metavariables made under it, `withNewFVar`'s `isClass?`).
fn entered<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    x: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>, &mut Simp) -> R<T>,
) -> R<T> {
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let c = crate::assign::lctx_code(chk, x).expect("a have's variable");
    chk.ctx.mctx_mut().open_locals.push(c);
    let r = crate::synth::with_new_local_instances(chk, &[x], 0)
        .and_then(|_| with_new_lemmas(chk, s, &[x], k));
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `mkLambda n .default t b`
fn lam<C: SimpHost>(chk: &mut Checker<'_, C>, n: NameId, t: ExprId, b: ExprId) -> ExprId {
    chk.st.mk_lam(n, t, b, slean_term::BinderInfo::Default)
}

/// `mkApp2 (mkConst ``Eq.refl [u]) a b`
fn eq_refl<C: SimpHost>(chk: &mut Checker<'_, C>, u: LevelId, a: ExprId, b: ExprId) -> ExprId {
    let k = mk_const(chk, "Eq.refl", &[u]);
    chk.st.mk_apps(k, &[a, b])
}

/// `simpHaveTelescopeAux info fixed used e i xs`
fn aux<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    tel: &Telescope<'_>,
    e: ExprId,
    i: usize,
    xs: &mut Vec<ExprId>,
) -> R<SimpHaveResult> {
    let info = tel.info;
    let Some(hinfo) = info.haves.get(i) else {
        return body(chk, s, info, e, xs);
    };
    let (x, val) = (hinfo.x, hinfo.value);
    let ExprView::Let(n, t, v, b, true) = chk.st.expr_view(e) else {
        unreachable!("a have telescope's have")
    };
    let us = [hinfo.level, info.level];
    if !tel.used.get(i).copied().unwrap_or(true) {
        // An unused `have`: not entered; the body simplified with a dummy for its variable
        // (`Expr.abstract` passes over a constant).
        message(chk, Class::SimpDebug, || {
            msg!["have telescope; unused ", n, " := ", val]
        });
        let dummy = mk_const(chk, "_simp_let_unused_dummy", &[]);
        xs.push(dummy);
        let rb = aux(chk, s, tel, b, i + 1, xs);
        xs.pop();
        let rb = rb?;
        let expr = chk.lower_loose_bvars(rb.expr, 1, 1);
        let expr_type = chk.lower_loose_bvars(rb.expr_type, 1, 1);
        let init_fn = lam(chk, n, t, rb.expr_init);
        let expr_init = chk.st.mk_app(init_fn, v);
        let expr_result = chk.lower_loose_bvars(rb.expr_result, 1, 1);
        let proof = if rb.modified {
            let k = mk_const(chk, "have_unused_dep'", &us);
            let h = lam(chk, n, t, rb.proof);
            chk.st.mk_apps(k, &[t, expr_type, v, init_fn, expr, h])
        } else {
            let k = mk_const(chk, "have_unused'", &us);
            let refl = eq_refl(chk, info.level, expr_type, expr);
            chk.st.mk_apps(k, &[t, expr_type, v, expr, expr, refl])
        };
        return Ok(SimpHaveResult {
            expr,
            expr_type,
            expr_init,
            expr_result,
            proof,
            modified: true,
        });
    }
    if tel.fixed.get(i).copied().unwrap_or(true) {
        // A fixed `have`: its value `dsimp`ed, the body simplified.
        let val2 = dsimp(chk, s, val)?;
        message(chk, Class::SimpDebug, || {
            msg!["have telescope; fixed ", n, " := ", val, " => ", val2]
        });
        let v_modified = val != val2;
        let v2 = if v_modified {
            chk.abstract_fvars(val2, xs)
        } else {
            v
        };
        let rb = entered(chk, s, x, |chk, s| {
            xs.push(x);
            let r = aux(chk, s, tel, b, i + 1, xs);
            xs.pop();
            r
        })?;
        let f = lam(chk, n, t, rb.expr);
        let expr = chk.st.mk_app(f, v2);
        let ty_fn = lam(chk, n, t, rb.expr_type);
        let expr_type = chk.st.mk_app(ty_fn, v2);
        let init_fn = lam(chk, n, t, rb.expr_init);
        let expr_init = chk.st.mk_app(init_fn, v);
        let expr_result = chk.st.mk_let(n, t, v2, rb.expr_result, true);
        let (proof, modified) = if rb.modified {
            let k = mk_const(chk, "have_body_congr_dep'", &us);
            let h = lam(chk, n, t, rb.proof);
            (chk.st.mk_apps(k, &[t, ty_fn, v2, init_fn, f, h]), true)
        } else {
            (eq_refl(chk, info.level, expr_type, expr), v_modified)
        };
        return Ok(SimpHaveResult {
            expr,
            expr_type,
            expr_init,
            expr_result,
            proof,
            modified,
        });
    }
    // A `have` that is not fixed: its value and the body simplified.
    let r = simp(chk, s, val)?;
    let (v2, val_modified, vproof) = if r.expr == val {
        (v, false, eq_refl(chk, hinfo.level, t, v))
    } else {
        let val2 = r.expr;
        let h = get_proof(chk, r)?;
        message(chk, Class::SimpDebug, || {
            msg!["have telescope; non-fixed ", n, " := ", val, " => ", val2]
        });
        (
            chk.abstract_fvars(val2, xs),
            true,
            chk.abstract_fvars(h, xs),
        )
    };
    let rb = entered(chk, s, x, |chk, s| {
        xs.push(x);
        let r = aux(chk, s, tel, b, i + 1, xs);
        xs.pop();
        r
    })?;
    let f = lam(chk, n, t, rb.expr);
    let expr = chk.st.mk_app(f, v2);
    let expr_type = chk.lower_loose_bvars(rb.expr_type, 1, 1);
    let init_fn = lam(chk, n, t, rb.expr_init);
    let expr_init = chk.st.mk_app(init_fn, v);
    let expr_result = chk.st.mk_let(n, t, v2, rb.expr_result, true);
    let (proof, modified) = match (val_modified, rb.modified) {
        (false, false) => (eq_refl(chk, info.level, expr_type, expr), false),
        (true, false) => {
            let k = mk_const(chk, "have_val_congr'", &us);
            (
                chk.st.mk_apps(k, &[t, expr_type, v, v2, init_fn, vproof]),
                true,
            )
        }
        (false, true) => {
            let k = mk_const(chk, "have_body_congr'", &us);
            let h = lam(chk, n, t, rb.proof);
            (chk.st.mk_apps(k, &[t, expr_type, v, init_fn, f, h]), true)
        }
        (true, true) => {
            let k = mk_const(chk, "have_congr'", &us);
            let h = lam(chk, n, t, rb.proof);
            (
                chk.st
                    .mk_apps(k, &[t, expr_type, v, v2, init_fn, f, vproof, h]),
                true,
            )
        }
    };
    Ok(SimpHaveResult {
        expr,
        expr_type,
        expr_init,
        expr_result,
        proof,
        modified,
    })
}

/// `simpHaveTelescopeAux`'s base case: the body simplified.
fn body<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    info: &HaveTelescopeInfo,
    e: ExprId,
    xs: &[ExprId],
) -> R<SimpHaveResult> {
    message(chk, Class::SimpDebug, || {
        msg!["have telescope; simplifying body ", info.body]
    });
    let expr_type = chk.abstract_fvars(info.body_type, xs);
    let r = simp(chk, s, info.body)?;
    if r.expr == info.body {
        let proof = eq_refl(chk, info.level, expr_type, e);
        return Ok(SimpHaveResult {
            expr: e,
            expr_type,
            expr_init: e,
            expr_result: e,
            proof,
            modified: false,
        });
    }
    let body2 = r.expr;
    let h = get_proof(chk, r)?;
    let expr = chk.abstract_fvars(body2, xs);
    let proof = chk.abstract_fvars(h, xs);
    // A `simpHaveTelescope` proof (a nested telescope's): its type hints dropped.
    if let Some((lhs, rhs, inner)) = detect_simp_have_lemma(chk, proof) {
        return Ok(SimpHaveResult {
            expr: rhs,
            expr_type,
            expr_init: lhs,
            expr_result: expr,
            proof: inner,
            modified: true,
        });
    }
    Ok(SimpHaveResult {
        expr,
        expr_type,
        expr_init: e,
        expr_result: expr,
        proof,
        modified: true,
    })
}

/// `detectSimpHaveLemma proof`: `@id (Eq _ _ _) (@id (Eq _ lhs rhs) p)` with `p` an application of
/// a `have_*'` theorem (each part read through `cleanupAnnotations`, as `let_expr` reads it): `lhs`,
/// `rhs` and `p`.
fn detect_simp_have_lemma<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    proof: ExprId,
) -> Option<(ExprId, ExprId, ExprId)> {
    let id_args = |chk: &mut Checker<'_, C>, e: ExprId| -> Option<(ExprId, ExprId)> {
        let e = crate::simp_arith::cleanup_annotations(chk, e);
        let ExprView::App(f, p) = chk.st.expr_view(e) else {
            return None;
        };
        let ExprView::App(g, ty) = chk.st.expr_view(f) else {
            return None;
        };
        let ExprView::Const(c, _) = chk.st.expr_view(g) else {
            return None;
        };
        (c == super::name(chk, "id")).then_some((ty, p))
    };
    let (eq, proof1) = id_args(chk, proof)?;
    if !super::is_app_of_arity(chk, eq, "Eq", 3) {
        return None;
    }
    let (eq1, proof2) = id_args(chk, proof1)?;
    let eq1 = crate::simp_arith::cleanup_annotations(chk, eq1);
    if !super::is_app_of_arity(chk, eq1, "Eq", 3) {
        return None;
    }
    let (_, args) = super::spine(chk, eq1);
    let (lhs, rhs) = (args[1], args[2]);
    let (head, _) = super::spine(chk, proof2);
    let ExprView::Const(c, _) = chk.st.expr_view(head) else {
        return None;
    };
    let lemma = [
        "have_unused_dep'",
        "have_unused'",
        "have_body_congr_dep'",
        "have_val_congr'",
        "have_body_congr'",
        "have_congr'",
    ]
    .iter()
    .any(|&l| c == super::name(chk, l));
    lemma.then_some((lhs, rhs, proof2))
}

/// `Meta.simpHaveTelescope e zetaUnusedMode` through Simp's adapter (`zetaUnusedMode` is
/// `.singlePass` under `cfg.zetaUnused`, `.no` otherwise, so `toResult` keeps the unused `have`s
/// the single pass left): the simplified telescope, and the proof under its two type hints
/// (`mkExpectedPropHint`).
pub(super) fn simp_have_telescope<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Res> {
    let info = get_have_telescope_info(chk, e)?;
    let (fixed, used) = compute_fixed_used(&info, !s.cfg.zeta_unused);
    let tel = Telescope {
        info: &info,
        fixed,
        used,
    };
    let mut xs = Vec::with_capacity(info.haves.len());
    let r = aux(chk, s, &tel, e, 0, &mut xs)?;
    if !r.modified {
        return Ok(Res::of(e));
    }
    let u = info.level;
    let eq = mk_const(chk, "Eq", &[u]);
    let inner_prop = chk.st.mk_apps(eq, &[r.expr_type, r.expr_init, r.expr]);
    let outer_prop = chk.st.mk_apps(eq, &[r.expr_type, e, r.expr_result]);
    let id = mk_const(chk, "id", &[LevelId::ZERO]);
    let inner = chk.st.mk_apps(id, &[inner_prop, r.proof]);
    let proof = chk.st.mk_apps(id, &[outer_prop, inner]);
    Ok(Res {
        expr: r.expr_result,
        proof: Some(proof),
        cache: true,
    })
}
