//! Binders in the native elaborator: `fun x => e`, `fun (x : A) => e` (Lean v4.36.0's `elabFun`,
//! `elabFunBinders`, `FunBinders.elabFunBinderViews` and `propagateExpectedType`), `∀ x, p` and
//! `(x : A) → B` (`elabForall`, `elabDepArrow`, `elabBinders`), src/Lean/Elab/Binders.lean;
//! `elabType`, src/Lean/Elab/Term/TermElabM.lean; `withLocalDecl`, src/Lean/Meta/Basic.lean;
//! Copyright (c) 2019 Microsoft Corporation, Apache 2.0).
//!
//! Each binder becomes a local of the session, its name taken from the generator as
//! `mkFreshFVarId` takes it; the body is elaborated under the binders and `mkLambdaFVars`
//! abstracts them. The `TermInfo`s recorded under a binder carry its scope
//! ([`crate::elab::ElabLocal`]), so that the host gives them the local context with the binder in
//! it, as Lean's elaborator does. It declines: a binder whose type is a class (a local instance
//! of the body's type class resolution), a binder type still holding metavariables at the end
//! (Lean reports them through the error contexts `registerFailedToInferBinderTypeInfo` makes), a
//! metavariable made under the binders still unassigned at the end other than a pending instance
//! (which `elimMVarDeps` abstracts, as Lean's `mkLambdaFVars` does), and a body whose type needs a
//! coercion.

use crate::elab::{
    ElabNames, ElabState, ElabTerm, cleanup_annotations, ensure_has_type, ensure_is_type,
    whnf_forall,
};
use crate::{ArenaCtx, Checker, decline, inst};
use slean_kernel::R;
use slean_term::{BinderInfo, ExprId, ExprView, LevelView, NameId, Terms as _, TermsMut as _};

/// A binder of `fun` (`BinderView`).
#[derive(Clone, Debug)]
pub struct FunBinder {
    /// `binderView.id.getId`.
    pub name: NameId,
    /// `binderView.type` (a hole when the binder has none).
    pub ty: Box<ElabTerm>,
    /// `binderView.bi`.
    pub bi: BinderInfo,
    /// Syntax slot of `binderView.ref`, where the binder's `TermInfo` goes (`isBinder`).
    pub ref_idx: u32,
}

/// `elabFun`'s `elabFunBinders binders expectedType? fun xs expectedType? => do let e ←
/// elabTermEnsuringType body expectedType?; mkLambdaFVars xs e`.
pub(crate) fn elab_fun<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    binders: &[FunBinder],
    body: &ElabTerm,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let open = chk.ctx.mctx().open_locals.len();
    let mark = es.mark();
    let r = elab_fun_go(chk, es, binders, body, expected_ty);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    es.restore(mark);
    r
}

fn elab_fun_go<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    binders: &[FunBinder],
    body: &ElabTerm,
    mut expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let mut xs = Vec::with_capacity(binders.len());
    for b in binders {
        // `elabType binderView.type`, in the previous binders' context, and
        // `registerFailedToInferBinderTypeInfo type binderView`.
        let ty = elab_type(chk, es, &b.ty)?;
        es.type_levels(ty, b.ref_idx, Some(b.name), false);
        // `mkFreshFVarId`; `lctx.mkLocalDecl fvarId id type bi`.
        let Some(name_idx) = chk.ctx.mctx().next_name_idx() else {
            return decline("fun: a binder under a silent name generator");
        };
        chk.ctx.mctx_mut().skip_name();
        let x = chk.mk_local_decl(b.name, ty, b.bi);
        es.open_local(x, name_idx);
        // `addTermInfo' (lctx? := some lctx) (isBinder := true) binderView.ref fvar`.
        es.record_binder(b.ref_idx, x);
        // `propagateExpectedType fvar type`.
        expected_ty = propagate_expected_type(chk, &es.names(), x, ty, expected_ty)?;
        // `isClass? type`: a class makes the binder a local instance of the body.
        if crate::synth::is_class(chk, ty)?.is_some() {
            return decline("fun: a binder whose type is a class");
        }
        let code = crate::assign::lctx_code(chk, x).expect("a binder's variable");
        chk.ctx.mctx_mut().open_locals.push(code);
        xs.push(x);
    }
    // `elabTermEnsuringType body expectedType?`.
    let e = crate::elab::elab_term_go(chk, es, body, expected_ty)?;
    ensure_has_type(chk, e, expected_ty)?;
    let e = close_binders(chk, es, &xs, e)?;
    crate::synth::mk_lambda_fvars(chk, &xs, e, false)
}

/// `elabForall` / `elabDepArrow`: `elabBinders binders fun xs => do mkForallFVars xs (← elabType
/// body)`. Each binder is `elabBinderViews`' `withLocalDecl`: its type with `elabType` under the
/// binders before it, then the free variable (`mkFreshFVarId`) in the local context in which
/// `withNewFVar`'s `isClass?` reads its type, then its `TermInfo` (`addLocalVarInfo`).
pub(crate) fn elab_forall<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    binders: &[FunBinder],
    body: &ElabTerm,
) -> R<ExprId> {
    let open = chk.ctx.mctx().open_locals.len();
    let mark = es.mark();
    let r = elab_forall_go(chk, es, binders, body);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    es.restore(mark);
    r
}

fn elab_forall_go<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    binders: &[FunBinder],
    body: &ElabTerm,
) -> R<ExprId> {
    let mut xs = Vec::with_capacity(binders.len());
    for b in binders {
        // `elabType binderView.type`, then `registerFailedToInferBinderTypeInfo type binderView`.
        let ty = elab_type(chk, es, &b.ty)?;
        es.type_levels(ty, b.ref_idx, Some(b.name), false);
        // `withLocalDecl`: `mkFreshFVarId`, the declaration in the local context, then
        // `withNewFVar`'s `isClass?` there.
        let Some(name_idx) = chk.ctx.mctx().next_name_idx() else {
            return decline("forall: a binder under a silent name generator");
        };
        chk.ctx.mctx_mut().skip_name();
        let x = chk.mk_local_decl(b.name, ty, b.bi);
        es.open_local(x, name_idx);
        let code = crate::assign::lctx_code(chk, x).expect("a binder's variable");
        chk.ctx.mctx_mut().open_locals.push(code);
        if crate::synth::is_class(chk, ty)?.is_some() {
            return decline("forall: a binder whose type is a class");
        }
        // `addLocalVarInfo binderView.ref fvar`.
        es.record_binder(b.ref_idx, x);
        xs.push(x);
    }
    // `elabType term`.
    let e = elab_type(chk, es, body)?;
    let e = close_binders(chk, es, &xs, e)?;
    crate::synth::mk_forall_fvars(chk, &xs, e)
}

/// `elabLetDeclAux` on binderless `let x [: ty] := val; body` (`nondep = false`) and
/// `have x [: ty] := val; body` (`nondep = true`) (`src/Lean/Elab/Binders.lean`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn elab_let<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    name: NameId,
    ty: (&ElabTerm, u32),
    val: &ElabTerm,
    body: &ElabTerm,
    nondep: bool,
    ref_idx: u32,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let open = chk.ctx.mctx().open_locals.len();
    let mark = es.mark();
    let r = elab_let_go(chk, es, name, ty, val, body, nondep, ref_idx, expected_ty);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    es.restore(mark);
    r
}

#[allow(clippy::too_many_arguments)]
fn elab_let_go<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    name: NameId,
    (ty_term, ty_idx): (&ElabTerm, u32),
    val_term: &ElabTerm,
    body_term: &ElabTerm,
    nondep: bool,
    ref_idx: u32,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    // `withSynthesize (mayPostpone := .partial) (elabType typeStx)` outside the binding's scope.
    let outer_scope = es.enter_synth_scope();
    let ty = elab_type(chk, es, ty_term)?;
    crate::elab::synthesize_pending_insts(chk, es, es.scope_from(), true)?;
    es.leave_synth_scope(outer_scope);
    // `registerCustomErrorIfMVar type typeStx …`, `registerLevelMVarErrorExprInfo type typeStx …`.
    es.type_levels(ty, ty_idx, None, nondep);
    // `elabTermEnsuringType valStx (some type)` outside the binding's scope.
    let val = crate::elab::elab_term_go(chk, es, val_term, Some(ty))?;
    ensure_has_type(chk, val, Some(ty))?;
    // `elabBindersEx binders …`, no binders: its `universeConstraintsCheckpoint` once the type and
    // the value are elaborated, before the body is.
    crate::elab::univ_checkpoint(chk)?;
    // `withLetDecl id type val (nondep := nondep)`: `mkFreshFVarId`, declare local, `addLocalVarInfo`.
    let Some(name_idx) = chk.ctx.mctx().next_name_idx() else {
        return decline("let: under a silent name generator");
    };
    chk.ctx.mctx_mut().skip_name();
    // For `have` (`nondep = true`), Lean's `whnfEasyCases` and `isDefEqQuick` never zeta-unfold
    // the local declaration, so `chk.mk_local_decl` gives exact opaque semantics inside `body`
    // while `ElabLocal.value = Some((val, true))` preserves the `LocalDecl.ldecl` for
    // `TermInfo`/write-back and `st.mk_let(..., true)` builds the nondependent `letE`.
    // `withLetDecl` registers class-typed `let`/`have` binders as local instances (`isClass?`);
    // decline to Lean's elaborator just like `elab_fun` and `elab_forall`.
    if crate::synth::is_class(chk, ty)?.is_some() {
        return decline("let: a binder whose type is a class");
    }
    let x = if nondep {
        chk.mk_local_decl(name, ty, BinderInfo::Default)
    } else {
        chk.mk_let_decl(name, ty, val)
    };
    es.open_local_let(x, name_idx, val, nondep);
    let code = crate::assign::lctx_code(chk, x).expect("a let binding's variable");
    chk.ctx.mctx_mut().open_locals.push(code);
    es.record_binder(ref_idx, x);
    // `elabTermEnsuringType body expectedType?` under `x`.
    let body_e = crate::elab::elab_term_go(chk, es, body_term, expected_ty)?;
    ensure_has_type(chk, body_e, expected_ty)?;
    let body_e = inst(chk, body_e);
    let body_e = close_binders(chk, es, &[x], body_e)?;
    // `mkLetFVars #[x] body (usedLetOnly := false) (generalizeNondepLet := false)`: the type and the
    // value instantiated by `elimMVarDeps` ([`crate::elim_inst`]).
    let ty = crate::assign::head_beta(chk, ty);
    let ty_final = crate::elim_inst(chk, ty);
    let val_final = crate::elim_inst(chk, val);
    let body_abs = chk.abstract_fvars(body_e, &[x]);
    Ok(chk.st.mk_let(name, ty_final, val_final, body_abs, nondep))
}

/// What `mkLambdaFVars` / `mkForallFVars` needs of the binders `xs` and the term `e` under them:
/// binder types without metavariables (Lean reports them through the error contexts
/// `registerFailedToInferBinderTypeInfo` makes), and no metavariable made under the binders left
/// unassigned but pending instances, which `elimMVarDeps` abstracts over the binders.
fn close_binders<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    xs: &[ExprId],
    e: ExprId,
) -> R<ExprId> {
    // `mkLambdaFVars` / `mkForallFVars` instantiate as `elimMVarDeps` does: the assigned
    // expression metavariables, not the universe ones, which Meta's later `inferType` normalizes
    // (`Level.normalize` orders a universe metavariable by its number, a parameter by its name).
    let mut e = crate::elim_inst(chk, e);
    for &x in xs {
        let ty = chk.local_decl(x).expect("a binder's variable").ty;
        if has_unassigned_mvar(chk, ty) {
            return decline("binders: a binder type Lean would report as not inferred");
        }
    }
    let pending = open_mvars(chk, xs, e);
    if !pending.is_empty() {
        // An instance still pending under the binders reaches Lean's `mkLambdaFVars` unassigned:
        // `elimMVarDeps` replaces it by an auxiliary metavariable made outside them, applied to
        // the binders it depends on (`?m := ?n xs`), and Lean's next `synthesizeSyntheticMVars`
        // synthesizes `?m` through that value (`isDefEq (?n xs) inst`). Any other metavariable
        // left there is one Lean reports or solves later: declined.
        if pending.iter().any(|&m| !es.is_pending_inst(m)) {
            return decline("binders: a metavariable under the binders left unassigned");
        }
        e = crate::assign::elim_mvar_deps(chk, xs, e)?;
    }
    Ok(e)
}

/// `elabType stx`: the term elaborated against `Sort ?u` (`?u` a fresh universe metavariable),
/// then `ensureType`.
pub(crate) fn elab_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    ty: &ElabTerm,
) -> R<ExprId> {
    let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
    let sort_u = chk.st.mk_sort(u);
    let t = crate::elab::elab_term_go(chk, es, ty, Some(sort_u))?;
    ensure_is_type(chk, t)?;
    Ok(t)
}

/// `FunBinders.propagateExpectedType`: the expected type's binder domain unified with the binder's
/// type (the answer ignored), and the expected type of what follows its body at `x`.
fn propagate_expected_type<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    x: ExprId,
    ty: ExprId,
    expected_ty: Option<ExprId>,
) -> R<Option<ExprId>> {
    let Some(et) = expected_ty else {
        return Ok(None);
    };
    let et = whnf_forall(chk, et)?;
    let ExprView::Pi(_, d, b, _) = chk.st.expr_view(et) else {
        return Ok(None);
    };
    let d = cleanup_annotations(chk, names, d);
    crate::defeq::is_def_eq(chk, ty, d)?;
    Ok(Some(chk.instantiate_body(b, x)))
}

/// Whether an unassigned metavariable is left in `e`, looked for through the values of the assigned
/// ones, which stay as they are: `instantiateMVars` would write their instantiations over them.
fn has_unassigned_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let mut seen = crate::FxHashSet::default();
    let mut todo = vec![e];
    let mut levels = Vec::new();
    while let Some(e) = todo.pop() {
        if !chk.st.expr(e).has_mvar() || !seen.insert(e) {
            continue;
        }
        match chk.st.expr_view(e) {
            ExprView::MVar(_) => match chk.ctx.mctx().value(e) {
                Some(v) => todo.push(v),
                None => return true,
            },
            ExprView::App(f, a) => todo.extend([f, a]),
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => todo.extend([d, b]),
            ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            ExprView::MData(_, x) | ExprView::Proj(_, _, x) => todo.push(x),
            ExprView::Sort(l) => levels.push(l),
            ExprView::Const(_, ls) => levels.extend_from_slice(chk.st.levels(ls)),
            _ => {}
        }
    }
    while let Some(l) = levels.pop() {
        match chk.st.level_view(l) {
            LevelView::MVar(_) => match chk.ctx.mctx().level_value(l) {
                Some(v) => levels.push(v),
                None => return true,
            },
            LevelView::Succ(a) => levels.push(a),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => levels.extend([a, b]),
            LevelView::Zero | LevelView::Param(_) => {}
        }
    }
    false
}

/// The unassigned metavariables of `e` (instantiated) with one of `xs` in their local context,
/// each once: those `mkLambdaFVars`' `elimMVarDeps` replaces.
fn open_mvars<C: ArenaCtx>(chk: &mut Checker<'_, C>, xs: &[ExprId], e: ExprId) -> Vec<ExprId> {
    let mut found = Vec::new();
    if !chk.st.expr(e).has_expr_mvar() {
        return found;
    }
    let codes: Vec<u32> = xs
        .iter()
        .filter_map(|&x| crate::assign::lctx_code(chk, x))
        .collect();
    let mut stack = vec![e];
    let mut seen = crate::FxHashSet::default();
    while let Some(t) = stack.pop() {
        if !chk.st.expr(t).has_expr_mvar() || !seen.insert(t) {
            continue;
        }
        match chk.st.expr_view(t) {
            ExprView::MVar(_) => {
                crate::ensure_mvar(chk, t);
                if chk.ctx.mctx().value(t).is_some() {
                    continue;
                }
                let open = match chk.ctx.mctx().decl(t) {
                    Some(d) => d.lctx.iter().any(|k| codes.contains(k)),
                    None => true,
                };
                if open {
                    found.push(t);
                }
            }
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => {
                stack.push(d);
                stack.push(b);
            }
            ExprView::Let(_, t1, v, b, _) => {
                stack.push(t1);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, x) | ExprView::Proj(_, _, x) => stack.push(x),
            _ => {}
        }
    }
    found
}
