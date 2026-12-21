//! Meta's definitional equality with metavariables (`isExprDefEqAuxImpl` and the rules it
//! tries, Lean v4.36.0's `src/Lean/Meta/ExprDefEq.lean`; Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0) on `slean-term` terms, assigning the native metavariable context.
//!
//! The steps are Meta's, in Meta's order, with or without metavariables: the verdicts and the
//! assignments are Meta's (the kernel's definitional equality differs, e.g. it does not raise
//! the transparency for implicit arguments). A step outside the subset (instance synthesis,
//! unification hints, postponed universe constraints, auxiliary metavariables, delayed
//! assignments) declines.

use crate::Checker;
use crate::assign::{
    has_loose_bvar, is_def_eq_mvar_self, is_def_eq_quick_mvar_mvar, lower_loose_bvars,
    process_assignment_prime,
};
use crate::funinfo::{default_whnf, fun_info, is_prop_type};
use crate::level::{is_level_def_eq, is_list_level_def_eq};
use crate::offset::is_def_eq_offset;
use crate::{ArenaCtx, Config, MVarKind, ProjMode, Transparency, decline, inst};
use slean_kernel::R;
use slean_term::decl::{ConstantInfo, ReducibilityHints};
use slean_term::{BinderInfo, ExprId, ExprView, LevelId, NameId, Shape, Terms as _, TermsMut as _};

/// Meta's `LBool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LB {
    /// `true`
    True,
    /// `false`
    False,
    /// `undef`: the rule does not decide.
    Undef,
}

impl LB {
    /// `Bool.toLBool`
    pub fn of(b: bool) -> LB {
        if b { LB::True } else { LB::False }
    }
}

/// `whenUndefDo x k`
macro_rules! when_undef {
    ($x:expr) => {
        match $x {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
    };
}

thread_local! {
    /// The address of a local of the outermost question's frame (0: none running), and the stack
    /// the question may use below it ([`crate::checker::stack_budget`]): deeper stops with
    /// `maxRecDepth`'s error, as Lean's recursion would run out of its thread's stack.
    static STACK_BASE: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// `checkpointDefEq x (mayPostpone := true)` (Lean/Meta/Basic.lean): clears `defEqTrans` and
/// `postponed`, runs `f`, re-checks newly postponed level constraints via `processPostponed`,
/// prepends the saved postponed list on `true`, and restores the saved state (`MCtx`, `postponed`
/// and [`crate::StateMark`]'s parts) on `false` or `Err`.
pub(crate) fn check_point<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: impl FnOnce(&mut Checker<'_, C>) -> R<bool>,
) -> R<bool> {
    // `checkpointDefEq` empties the transient cache and isolates newly postponed level constraints.
    chk.ctx.mctx_mut().def_eq_trans.clear();
    let saved_postponed = chk.ctx.mctx_mut().take_postponed();
    let cp = chk.ctx.mctx().checkpoint();
    let state = C::state_mark(chk);
    let r = (|| -> R<bool> {
        if f(chk)? && crate::level::process_postponed(chk, true)? {
            return Ok(true);
        }
        Ok(false)
    })();
    match r {
        Ok(true) => {
            chk.ctx
                .mctx_mut()
                .restore_prepend_postponed(saved_postponed);
            Ok(true)
        }
        Ok(false) => {
            chk.ctx.mctx_mut().rollback(cp);
            chk.ctx.mctx_mut().set_postponed(saved_postponed);
            C::state_rollback(chk, state);
            Ok(false)
        }
        Err(e) => {
            // `catch ex => s.restore; throw ex`
            chk.ctx.mctx_mut().rollback(cp);
            chk.ctx.mctx_mut().set_postponed(saved_postponed);
            C::state_rollback(chk, state);
            Err(e)
        }
    }
}

pub(crate) fn implicit_config_traced<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> Config {
    let cfg = chk.ctx.config();
    if C::defeq_tracing(chk) && cfg.transparency < Transparency::Implicit {
        C::defeq_trace_push(
            chk,
            crate::trace::DefEqTraceEvent::TransparencyBump {
                from: cfg.transparency,
            },
        );
    }
    implicit_config(cfg)
}

/// `withImplicitConfig`'s configuration.
pub(crate) fn implicit_config(mut cfg: Config) -> Config {
    if cfg.transparency < Transparency::Implicit {
        cfg.transparency = Transparency::Implicit;
    }
    full_reduction(cfg)
}

/// `withInferTypeConfig`'s configuration.
pub fn infer_type_config(mut cfg: Config) -> Config {
    if cfg.transparency < Transparency::Default {
        cfg.transparency = Transparency::Default;
    }
    cfg = full_reduction(cfg);
    cfg.eta_struct = 0;
    cfg
}

/// `withExactInstancesConfig`'s configuration.
pub(crate) fn instances_config(mut cfg: Config) -> Config {
    cfg.transparency = Transparency::Instances;
    full_reduction(cfg)
}

fn full_reduction(mut cfg: Config) -> Config {
    cfg.beta = true;
    cfg.iota = true;
    cfg.zeta = true;
    cfg.zeta_have = true;
    cfg.zeta_delta = true;
    cfg.proj = ProjMode::YesWithDelta;
    cfg
}

/// `unfoldDefinition? e`: the value applied to the arguments, `betaRev` with zeta
/// (`deltaBetaDefinition`).
pub(crate) fn unfold_definition<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<ExprId>> {
    use crate::ctx::Delta;
    match C::delta(chk, e)? {
        // The context's `unfoldDefinition?` (its `deltaBetaDefinition`, smart unfolding): the
        // result as it is, beta-reduced once already (a `fun` an argument brings stays applied).
        Delta::To(next) => Ok(Some(next)),
        Delta::Stop => Ok(None),
        // The kernel's unfolding: the value applied to the arguments, beta-reduced as
        // `deltaBetaDefinition` does (`betaRev` with `useZeta`).
        Delta::Kernel => {
            // The unfolding apart, so that the value applied to the arguments is not built only
            // to be taken apart again for `betaRev`: its spine is the value's own arguments, then
            // `e`'s.
            let (h, args) = match chk.unfold_definition_ctx_parts(e)? {
                None => return Ok(None),
                Some(crate::checker::Unfolded::Term(r)) => spine(chk, r),
                Some(crate::checker::Unfolded::Parts(f, args)) => {
                    let (h, mut all) = spine(chk, f);
                    all.extend_from_slice(&args);
                    (h, all)
                }
            };
            Ok(Some(crate::beta_rev(chk, h, &args, true)))
        }
    }
}

/// `whnfCore e`
fn whnf_core<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    chk.whnf_core(e, false, false)
}

fn has_expr_mvar<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    chk.st.expr(e).has_expr_mvar()
}

fn is_mvar<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    matches!(chk.st.expr_view(e), ExprView::MVar(_))
}

#[inline]
fn spine<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> (ExprId, crate::SpineArgs) {
    crate::app_spine_small(&chk.st, e)
}

fn const_head<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<(NameId, Vec<LevelId>)> {
    match chk.st.expr_view(chk.st.app_head(e)) {
        ExprView::Const(c, ls) => Some((c, chk.st.levels(ls).to_vec())),
        _ => None,
    }
}

/// `isDefEq t s` (`Meta.isExprDefEq`): `resetDefEqPermCaches`, then
/// `checkpointDefEq (isExprDefEqAux t s)`.
pub fn is_def_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    // `withReader (fun ctx => { ctx with defEqCtx? := some { lhs := t, rhs := s, .. } })`
    let outer = chk.ctx.mctx_mut().def_eq_ctx.replace((t, s));
    let r = is_def_eq_question(chk, t, s);
    chk.ctx.mctx_mut().def_eq_ctx = outer;
    r
}

/// [`is_def_eq`] as a question of its own: a constraint it postpones names no sides
/// ([`crate::Postponed::ctx`]), the question's own.
pub fn is_def_eq_question<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    chk.ctx.mctx_mut().def_eq_perm.clear();
    check_point(chk, |chk| is_expr_def_eq_aux(chk, t, s))
}

/// `Meta.isExprDefEqAux t s`
pub fn is_expr_def_eq_aux<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    C::check_heartbeats(chk)?;
    let d = DEPTH.with(|d| {
        let v = d.get();
        d.set(v + 1);
        v
    });
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            DEPTH.with(|d| d.set(d.get() - 1));
        }
    }
    let _leave = Leave;
    if d > C::max_rec_depth(chk) {
        C::record_defeq_stop(chk, crate::DefEqStop::MaxRecDepth);
        return decline("isDefEq: too deep");
    }
    let here = std::ptr::addr_of!(d) as usize;
    let (base, budget) = STACK_BASE.with(|b| {
        if d == 0 {
            b.set((here, crate::checker::stack_budget::<C>()));
        }
        b.get()
    });
    if base.abs_diff(here) > budget {
        C::record_defeq_stop(chk, crate::DefEqStop::MaxRecDepth);
        return decline("isDefEq: the engine's stack budget");
    }
    if crate::tracing() {
        let (a, b) = (chk.pp(t), chk.pp(s));
        crate::trace(|| format!("{:w$}{a} =?= {b}", "", w = d as usize));
        let r = is_expr_def_eq_aux_go(chk, t, s);
        crate::trace(|| {
            format!(
                "{:w$}=> {r:?}",
                "",
                w = d as usize,
                r = r.as_ref().map_err(|e| e.msg.clone())
            )
        });
        return r;
    }
    if C::defeq_tracing(chk) {
        let tr = chk.ctx.config().transparency;
        let ti = inst(chk, t);
        let si = inst(chk, s);
        C::defeq_trace_push(
            chk,
            crate::trace::DefEqTraceEvent::Enter {
                t: ti,
                s: si,
                transparency: tr,
            },
        );
        let r = is_expr_def_eq_aux_go(chk, t, s);
        let outcome = match &r {
            Ok(true) => crate::synth::SynthTraceOutcome::Ok,
            Ok(false) => crate::synth::SynthTraceOutcome::Fail,
            Err(_) => crate::synth::SynthTraceOutcome::Stuck,
        };
        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::Exit { outcome });
        return r;
    }
    is_expr_def_eq_aux_go(chk, t, s)
}

fn is_expr_def_eq_aux_go<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    when_undef!(is_def_eq_quick(chk, t, s)?);
    when_undef!(is_def_eq_proof_irrel(chk, t, s)?);
    let (t2, s2) = whnf_core_pair_at_def_eq(chk, t, s)?;
    if t2 != t || s2 != s {
        return is_expr_def_eq_aux(chk, t2, s2);
    }
    let t = inst(chk, t);
    let s = inst(chk, s);
    // `mkCacheKey t s` / `getCachedResult`: a term with a metavariable goes to the transient
    // cache, others to the permanent one (emptied by every `isDefEq`, `resetDefEqPermCaches`).
    let key = chk.ctx.config().lean_key();
    let permanent = !chk.st.expr(t).has_mvar() && !chk.st.expr(s).has_mvar();
    // `DefEqCacheKey`'s `BEq` compares the terms by `Expr.eqv` (binder names and infos aside).
    let pair = |chk: &mut Checker<'_, C>, t: ExprId, s: ExprId| {
        let (t, s) = (
            crate::eqv_key_of(&mut chk.st, t),
            crate::eqv_key_of(&mut chk.st, s),
        );
        if t.raw() <= s.raw() {
            (t, s, key)
        } else {
            (s, t, key)
        }
    };
    let k = pair(chk, t, s);
    let cached = if permanent {
        chk.ctx.mctx().def_eq_perm.get(&k).copied()
    } else {
        chk.ctx.mctx().def_eq_trans.get(&k).copied()
    };
    if let Some(r) = cached {
        crate::trace(|| format!("  cache {r}"));
        return Ok(r);
    }
    let num_postponed = chk.ctx.mctx().num_postponed();
    let r = is_expr_def_eq_expensive(chk, t, s)?;
    // `cacheResult`: only cache when no universe level constraints were postponed
    // (`Lean.Meta.ExprDefEq`: `if numPostponed == (← getNumPostponed)`). A transient key is
    // made again from the terms instantiated now.
    if chk.ctx.mctx().num_postponed() == num_postponed {
        if permanent {
            chk.ctx.mctx_mut().def_eq_perm.insert(k, r);
        } else {
            let (t, s) = (inst(chk, t), inst(chk, s));
            let k = pair(chk, t, s);
            chk.ctx.mctx_mut().def_eq_trans.insert(k, r);
        }
    }
    Ok(r)
}

/// Whether `whnf_core` can do anything beyond `tick()?` and returning `Ok(e)`.
#[inline]
fn needs_whnf_core<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    match chk.st.expr(e).kind() {
        slean_term::ExprKind::BVar
        | slean_term::ExprKind::Sort
        | slean_term::ExprKind::Pi
        | slean_term::ExprKind::Const
        | slean_term::ExprKind::Lam
        | slean_term::ExprKind::NatLit
        | slean_term::ExprKind::StrLit
        | slean_term::ExprKind::Hole => false,
        slean_term::ExprKind::FVar => chk.is_let_fvar(e),
        slean_term::ExprKind::MVar
        | slean_term::ExprKind::MData
        | slean_term::ExprKind::App
        | slean_term::ExprKind::Let
        | slean_term::ExprKind::Proj => true,
    }
}

/// Fused `whnfCoreAtDefEq t` + `whnfCoreAtDefEq s`: skips `C::with_config` (and its cache swaps)
/// when neither side can reduce in `whnf_core`, and switches config at most once when either can.
fn whnf_core_pair_at_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
    s: ExprId,
) -> R<(ExprId, ExprId)> {
    let need_t = needs_whnf_core(chk, t);
    let need_s = needs_whnf_core(chk, s);
    if !need_t && !need_s {
        chk.tick()?;
        chk.tick()?;
        return Ok((t, s));
    }
    let run = |chk: &mut Checker<'_, C>| -> R<(ExprId, ExprId)> {
        let t2 = if need_t {
            whnf_core(chk, t)?
        } else {
            chk.tick()?;
            t
        };
        let s2 = if need_s {
            whnf_core(chk, s)?
        } else {
            chk.tick()?;
            s
        };
        Ok((t2, s2))
    };
    if chk.ctx.flags().lazy_whnf_core {
        let mut cfg = chk.ctx.config();
        if cfg.proj != ProjMode::YesWithDeltaI {
            cfg.proj = ProjMode::YesWithDeltaI;
            return C::with_config(chk, cfg, run);
        }
    }
    run(chk)
}

/// `consumeLetIfZeta e`
fn consume_let_if_zeta<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let cfg = chk.ctx.config();
    if !(cfg.zeta || cfg.zeta_unused) {
        return e;
    }
    let consume_nondep = cfg.zeta_unused || cfg.zeta_have;
    // `consumeUnusedLet`: `let`s whose variable the body does not use.
    let mut e = e;
    loop {
        match chk.st.expr_view(e) {
            ExprView::Let(_, _, _, b, nondep) if !has_loose_bvar(chk, b, 0) => {
                if nondep && !consume_nondep {
                    return e;
                }
                e = lower_loose_bvars(chk, b);
            }
            ExprView::MData(_, x) if matches!(chk.st.expr_view(x), ExprView::Let(..)) => {
                return e;
            }
            _ => return e,
        }
    }
}

/// `patternAnnotation? e`: the body of an `_inaccessible` or `_patWithRef` annotation.
fn pattern_annotation<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<ExprId> {
    let ExprView::MData(m, x) = chk.st.expr_view(e) else {
        return None;
    };
    C::is_pattern_annotation(chk, m).then_some(x)
}

/// `Expr.etaExpanded? e`
fn eta_expanded<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<ExprId> {
    let mut n = 0u32;
    let mut b = e;
    while let ExprView::Lam(_, _, body, _) = chk.st.expr_view(b) {
        b = body;
        n += 1;
    }
    // `etaExpandedBody b n 0`
    let mut i = 0u32;
    let mut f = b;
    while n > 0 {
        let ExprView::App(g, a) = chk.st.expr_view(f) else {
            return None;
        };
        if !matches!(chk.st.expr_view(a), ExprView::BVar(j) if j == i) {
            return None;
        }
        f = g;
        n -= 1;
        i += 1;
    }
    if chk.st.expr(f).loose_bvar_range() > 0 {
        return None;
    }
    Some(f)
}

/// `etaEq t s`
fn eta_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> bool {
    eta_expanded(chk, t).is_some_and(|t| eqv(chk, t, s))
}

/// Lean's `==` on terms: structural, binder names and infos aside (`Expr.eqv`). Like C++
/// `expr_eq_fn`, pairs are recorded only once the comparison is past its first steps (most
/// comparisons stop at once).
pub(crate) fn eqv<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> bool {
    fn go<C: ArenaCtx>(
        chk: &Checker<'_, C>,
        a: ExprId,
        b: ExprId,
        seen: &mut crate::LazySeen<(ExprId, ExprId)>,
    ) -> bool {
        if a == b {
            return true;
        }
        let (na, nb) = (chk.st.expr(a), chk.st.expr(b));
        if na.kind() != nb.kind()
            || na.flags() != nb.flags()
            || na.loose_bvar_range() != nb.loose_bvar_range()
        {
            return false;
        }
        match (na.shape(), nb.shape()) {
            (Shape::App(f1, a1), Shape::App(f2, a2)) => {
                if !seen.first((a, b)) {
                    return true;
                }
                (f1 == f2 || go(chk, f1, f2, seen)) && (a1 == a2 || go(chk, a1, a2, seen))
            }
            (Shape::Lam(t1, b1), Shape::Lam(t2, b2)) | (Shape::Pi(t1, b1), Shape::Pi(t2, b2)) => {
                if !seen.first((a, b)) {
                    return true;
                }
                (t1 == t2 || go(chk, t1, t2, seen)) && (b1 == b2 || go(chk, b1, b2, seen))
            }
            (Shape::Let(t1, v1), Shape::Let(t2, v2)) => {
                if chk.st.let_nondep(a) != chk.st.let_nondep(b) {
                    return false;
                }
                if !seen.first((a, b)) {
                    return true;
                }
                let (b1, b2) = (chk.st.let_body(a), chk.st.let_body(b));
                (t1 == t2 || go(chk, t1, t2, seen))
                    && (v1 == v2 || go(chk, v1, v2, seen))
                    && (b1 == b2 || go(chk, b1, b2, seen))
            }
            (Shape::MData(_, x1), Shape::MData(_, x2)) => {
                if !seen.first((a, b)) {
                    return true;
                }
                x1 == x2 || go(chk, x1, x2, seen)
            }
            (Shape::Proj(i1, x1), Shape::Proj(i2, x2)) => {
                if i1 != i2 || chk.st.proj_struct(a) != chk.st.proj_struct(b) {
                    return false;
                }
                if !seen.first((a, b)) {
                    return true;
                }
                x1 == x2 || go(chk, x1, x2, seen)
            }
            // All remaining kinds (`BVar`, `FVar`, `MVar`, `Sort`, `Const`, `NatSmall`, `NatBig`,
            // `Str`) are uniquely hash-consed with no ignored metadata/binder fields, so `a != b`
            // guarantees structural inequality without touching `seen`.
            _ => false,
        }
    }
    if t == s {
        return true;
    }
    if let Some(cached) = chk.st.eqv_memo().get_pair(t, s) {
        return cached;
    }
    let mut seen = crate::LazySeen::new();
    let res = go(chk, t, s, &mut seen);
    if seen.visits() >= 4 {
        chk.st.eqv_memo().insert_pair(t, s, res);
    }
    res
}

/// `isDefEqQuick t s`
fn is_def_eq_quick<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<LB> {
    let t = consume_let_if_zeta(chk, t);
    let s = consume_let_if_zeta(chk, s);
    match (chk.st.expr_view(t), chk.st.expr_view(s)) {
        (
            ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_),
            ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_),
        ) => Ok(LB::of(t == s)),
        (ExprView::Sort(u), ExprView::Sort(v)) => Ok(LB::of(is_level_def_eq(chk, u, v)?)),
        (ExprView::Lam(..), ExprView::Lam(..)) | (ExprView::Pi(..), ExprView::Pi(..)) => {
            if eqv(chk, t, s) {
                Ok(LB::True)
            } else {
                Ok(LB::of(is_def_eq_binding(chk, t, s)?))
            }
        }
        (ExprView::FVar(_), ExprView::FVar(_)) => {
            if t == s {
                return Ok(LB::True);
            }
            // `FVarId.isLetVar`: a `have` is not one (`LocalDecl.isLet`, `allowNondep := false`).
            let is_let = |chk: &mut Checker<'_, C>, e: ExprId| {
                chk.is_let_fvar(e) && !C::is_nondep_let(chk, e)
            };
            if is_let(chk, t) || is_let(chk, s) {
                return Ok(LB::Undef);
            }
            is_def_eq_proof_irrel(chk, t, s)
        }
        _ => is_def_eq_quick_other(chk, t, s),
    }
}

/// `expandDelayedAssigned? t` (Lean/Meta/ExprDefEq.lean): expands a delayed-assigned head
/// metavariable when `instantiateMVars t != t` or when `assignSyntheticOpaque` is set and
/// `t` carries at least `d.fvars.len()` arguments.
fn expand_delayed_assigned<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    tf: ExprId,
    t: ExprId,
) -> Option<ExprId> {
    crate::ensure_mvar(chk, tf);
    let d = chk.ctx.mctx().delayed(tf)?.clone();
    let t_new = inst(chk, t);
    if t_new != t {
        return Some(t_new);
    }
    if !chk.ctx.config().assign_synthetic_opaque {
        return None;
    }
    let mut args = Vec::new();
    chk.st.app_spine(t, &mut args);
    if args.len() < d.fvars.len() {
        return None;
    }
    Some(chk.st.mk_apps(d.pending, &args[d.fvars.len()..]))
}

/// `isDefEqQuickOther t s`
fn is_def_eq_quick_other<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<LB> {
    if let Some(t) = pattern_annotation(chk, t) {
        return is_def_eq_quick(chk, t, s);
    }
    if let Some(s) = pattern_annotation(chk, s) {
        return is_def_eq_quick(chk, t, s);
    }
    if eqv(chk, t, s) {
        return Ok(LB::True);
    }
    if eta_eq(chk, t, s) || eta_eq(chk, s, t) {
        return Ok(LB::True);
    }
    let (tf, sf) = (chk.st.app_head(t), chk.st.app_head(s));
    let (tmv, smv) = (is_mvar(chk, tf), is_mvar(chk, sf));
    if !tmv && !smv {
        return Ok(LB::Undef);
    }
    if tmv {
        crate::ensure_mvar(chk, tf);
    }
    if smv {
        crate::ensure_mvar(chk, sf);
    }
    if tmv && chk.ctx.mctx().value(tf).is_some() {
        let t = inst(chk, t);
        return is_def_eq_quick(chk, t, s);
    }
    if smv && chk.ctx.mctx().value(sf).is_some() {
        let s = inst(chk, s);
        return is_def_eq_quick(chk, t, s);
    }
    if tmv && let Some(t2) = expand_delayed_assigned(chk, tf, t) {
        return is_def_eq_quick(chk, t2, s);
    }
    if smv && let Some(s2) = expand_delayed_assigned(chk, sf, s) {
        return is_def_eq_quick(chk, t, s2);
    }
    for (f, mv) in [(tf, tmv), (sf, smv)] {
        if mv && chk.ctx.mctx().decl(f).is_none() && !C::decode_mvar(chk, f) {
            return decline("isDefEqQuickOther: a metavariable the question did not decode");
        }
    }
    if tmv && smv && tf == sf {
        let ((_, ta), (_, sa)) = (spine(chk, t), spine(chk, s));
        return Ok(LB::of(is_def_eq_mvar_self(chk, tf, &ta, &sa)?));
    }
    let t_ok = tmv && crate::is_assignable(chk, tf);
    let s_ok = smv && crate::is_assignable(chk, sf);
    if C::defeq_tracing(chk) {
        C::defeq_trace_push(
            chk,
            crate::trace::DefEqTraceEvent::MVarPair {
                t,
                t_assign: t_ok,
                s,
                s_assign: s_ok,
            },
        );
    }
    match (t_ok, s_ok) {
        (true, false) => Ok(LB::of(process_assignment_prime(chk, t, s)?)),
        (false, true) => Ok(LB::of(process_assignment_prime(chk, s, t)?)),
        (false, false) => match is_def_eq_proof_irrel(chk, t, s)? {
            LB::True => Ok(LB::True),
            LB::False => Ok(LB::False),
            LB::Undef => {
                if chk.ctx.config().is_def_eq_stuck_ex {
                    if C::defeq_tracing(chk) {
                        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::Stuck { t, s });
                    }
                    return crate::throw_stuck();
                }
                Ok(LB::False)
            }
        },
        (true, true) => is_def_eq_quick_mvar_mvar(chk, t, s),
    }
}

/// `isDefEqProofIrrel t s`
fn is_def_eq_proof_irrel<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<LB> {
    if !chk.ctx.config().proof_irrelevance {
        return Ok(LB::Undef);
    }
    let quick = crate::infer::is_proof_quick(chk, t)?;
    match quick {
        LB::False => Ok(LB::Undef),
        _ => {
            let tt = crate::infer::infer_type(chk, t)?;
            if quick == LB::Undef && !is_prop_type(chk, tt)? {
                return Ok(LB::Undef);
            }
            let st = crate::infer::infer_type(chk, s)?;
            let r = if chk.ctx.flags().respect_transparency {
                is_expr_def_eq_aux(chk, tt, st)?
            } else {
                let cfg = infer_type_config(chk.ctx.config());
                C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, tt, st))?
            };
            Ok(LB::of(r))
        }
    }
}

/// `isDefEqBinding a b`: binders compared pairwise, each one's variable named after `a`'s binder
/// and of `a`'s domain; `b`'s domains then checked against them (`isDefEqBindingDomain`).
fn is_def_eq_binding<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    let mut fvars: Vec<ExprId> = Vec::new();
    let mut ds2: Vec<ExprId> = Vec::new();
    let (mut e1, mut e2) = (a, b);
    loop {
        let parts = match (chk.st.expr_view(e1), chk.st.expr_view(e2)) {
            (ExprView::Pi(n, d1, b1, bi), ExprView::Pi(_, d2, b2, _))
            | (ExprView::Lam(n, d1, b1, bi), ExprView::Lam(_, d2, b2, _)) => {
                Some((n, d1, d2, b1, b2, bi))
            }
            _ => None,
        };
        let Some((n, d1, d2, b1, b2, _bi)) = parts else {
            break;
        };
        let d1 = instantiate_rev(chk, d1, &fvars);
        let d2 = instantiate_rev(chk, d2, &fvars);
        // `mkFreshFVarId` (a name of the generator); `lctx.mkLocalDecl fvarId n d₁` (default
        // binder info).
        chk.ctx.mctx_mut().skip_name();
        let x = chk.mk_local_decl(n, d1, BinderInfo::Default);
        fvars.push(x);
        ds2.push(d2);
        e1 = b1;
        e2 = b2;
    }
    // The variables are in the local context of what is compared under them (`withLCtx'`).
    let open = chk.ctx.mctx().open_locals.len();
    for &x in &fvars {
        let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
        chk.ctx.mctx_mut().open_locals.push(c);
    }
    let tracing = C::defeq_tracing(chk);
    if tracing && !fvars.is_empty() {
        let binders = fvars
            .iter()
            .filter_map(|&x| {
                let ExprView::FVar(fv) = chk.st.expr_view(x) else {
                    return None;
                };
                let d = chk.local_decl(x)?;
                Some((fv.0, d.name, inst(chk, d.ty)))
            })
            .collect();
        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::BindingEnter { binders });
    }
    let insts = C::local_instances(chk).len();
    let r = (|| {
        // `isDefEqBindingDomain`: each domain against `b`'s, then its `isClass?` (whose telescope
        // takes the generator's names) before the next.
        for (i, &x) in fvars.iter().enumerate() {
            let ty = chk.local_decl(x).expect("a binder's variable").ty;
            if !is_expr_def_eq_aux(chk, ty, ds2[i])? {
                return Ok(false);
            }
            crate::synth::with_new_local_instances(chk, &[x], 0)?;
        }
        let e1 = instantiate_rev(chk, e1, &fvars);
        let e2 = instantiate_rev(chk, e2, &fvars);
        is_expr_def_eq_aux(chk, e1, e2)
    })();
    if tracing && !fvars.is_empty() {
        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::BindingExit);
    }
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `e.instantiateRev fvars`: loose `#i` (counting from the last) replaced.
fn instantiate_rev<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, fvars: &[ExprId]) -> ExprId {
    if fvars.is_empty() || chk.st.expr(e).loose_bvar_range() == 0 {
        return e;
    }
    // Abstracting the variables is the inverse: instantiate one binder at a time, innermost
    // variable `#0` = the last one.
    let mut r = e;
    let n = fvars.len();
    // Wrap as lambdas and instantiate in order: `fun x₀ … xₙ₋₁ => e` applied to `fvars`.
    let zero = chk.st.intern_level(slean_term::LevelView::Zero);
    let dummy = chk.st.mk_sort(zero);
    for _ in 0..n {
        r = chk
            .st
            .mk_lam(NameId::ANONYMOUS, dummy, r, BinderInfo::Default);
    }
    for &x in fvars {
        let ExprView::Lam(_, _, body, _) = chk.st.expr_view(r) else {
            unreachable!()
        };
        r = chk.instantiate_body(body, x);
    }
    r
}

/// `isDefEqEta a b`: `fun x => t =?= b` as `fun x => t =?= fun x => b x`, the binder named and
/// typed after `b`'s type (`whnfD`).
fn is_def_eq_eta<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<LB> {
    if !matches!(chk.st.expr_view(a), ExprView::Lam(..))
        || matches!(chk.st.expr_view(b), ExprView::Lam(..))
    {
        return Ok(LB::Undef);
    }
    let bt = crate::infer::infer_type(chk, b)?;
    let bt = default_whnf(chk, bt)?;
    let ExprView::Pi(n, d, _, c) = chk.st.expr_view(bt) else {
        return Ok(LB::Undef);
    };
    let bv = chk.st.mk_bvar(0);
    let body = chk.st.mk_app(b, bv);
    let b2 = chk.st.mk_lam(n, d, body, c);
    Ok(LB::of(is_expr_def_eq_aux(chk, a, b2)?))
}

/// `useEtaStruct inductName`
fn use_eta_struct<C: ArenaCtx>(chk: &mut Checker<'_, C>, induct: NameId) -> bool {
    match chk.ctx.config().eta_struct {
        0 => true,
        1 => !C::is_class(chk, induct),
        _ => false,
    }
}

/// The constructor `f` is, with its value.
fn ctor_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
) -> Option<(slean_term::decl::ConstructorVal, Vec<LevelId>)> {
    let ExprView::Const(c, ls) = chk.st.expr_view(f) else {
        return None;
    };
    let info = chk.find_or_load_const(c)?;
    match &*info {
        ConstantInfo::Ctor(v) => Some((v.clone(), chk.st.levels(ls).to_vec())),
        _ => None,
    }
}

/// `isAbstractedUnassignedMVar e`
fn is_abstracted_unassigned_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    match chk.st.expr_view(e) {
        ExprView::Lam(_, _, b, _) => is_abstracted_unassigned_mvar(chk, b),
        ExprView::App(f, _) => is_abstracted_unassigned_mvar(chk, f),
        ExprView::MVar(_) => crate::is_assignable(chk, e) && chk.ctx.mctx().value(e).is_none(),
        _ => false,
    }
}

/// `isEtaUnassignedMVar e`
fn is_eta_unassigned_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    match eta_expanded(chk, e) {
        Some(m) if is_mvar(chk, m) => {
            crate::is_assignable(chk, m) && chk.ctx.mctx().value(m).is_none()
        }
        _ => false,
    }
}

/// `isDefEqEtaStruct a b`: `b` a (possibly partially applied, Lean v4.37 `expandIfNeeded`,
/// `src/Lean/Meta/ExprDefEq.lean:178`) constructor application of a structure, `a` not one.
fn is_def_eq_eta_struct<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    let Some((cv, us)) = ctor_of(chk, chk.st.app_head(b)) else {
        return Ok(false);
    };
    let (_, bargs) = spine(chk, b);
    if !use_eta_struct(chk, cv.induct) {
        return Ok(false);
    }
    let af = chk.st.app_head(a);
    if ctor_of(chk, af).is_some() {
        return Ok(false);
    }
    let all = (cv.num_params + cv.num_fields) as usize;
    if bargs.len() > all {
        return Ok(false);
    }
    if !chk.is_non_rec_structure(cv.induct) {
        return Ok(false);
    }
    let at = crate::infer::infer_type(chk, a)?;
    let bt = crate::infer::infer_type(chk, b)?;
    if !is_def_eq(chk, at, bt)? {
        return Ok(false);
    }
    let np = cv.num_params as usize;
    let compare = |chk: &mut Checker<'_, C>, a: ExprId, bargs: &[ExprId]| -> R<bool> {
        if bargs.len() != all {
            return Ok(false);
        }
        for i in np..bargs.len() {
            let j = (i - np) as u32;
            // `mkProjFn ctorVal us params j a`: the field's projection function applied.
            let proj = mk_proj_fn(chk, &cv, &us, &bargs[..np], j, a)?;
            let pt = crate::infer::infer_type(chk, proj)?;
            if is_prop_type(chk, pt)? && !is_abstracted_unassigned_mvar(chk, bargs[i]) {
                continue;
            }
            if !is_def_eq(chk, proj, bargs[i])? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    check_point(chk, |chk| {
        if bargs.len() == all {
            return compare(chk, a, &bargs);
        }
        // spec 036 FR3: Lean v4.37 `expandIfNeeded` (`src/Lean/Meta/ExprDefEq.lean:178`): `b` is a
        // partially applied constructor whose type is `As -> fields -> I As` (no whnf needed).
        // Open its remaining `Forall` binders, apply both sides to them, and compare fields.
        let mut fvars: smallvec::SmallVec<[ExprId; 4]> = smallvec::SmallVec::new();
        let mut cur = bt;
        while let ExprView::Pi(n, d, body, bi) = chk.st.expr_view(cur) {
            let d = instantiate_rev(chk, d, &fvars);
            chk.ctx.mctx_mut().skip_name();
            let x = chk.mk_local_decl(n, d, bi);
            fvars.push(x);
            cur = body;
        }
        let open = chk.ctx.mctx().open_locals.len();
        for &x in &fvars {
            let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
            chk.ctx.mctx_mut().open_locals.push(c);
        }
        let insts = C::local_instances(chk).len();
        let res = (|| -> R<bool> {
            crate::synth::with_new_local_instances(chk, &fvars, 0)?;
            let a2 = chk.st.mk_apps(a, &fvars);
            let mut bargs2 = bargs.clone();
            bargs2.extend_from_slice(&fvars);
            compare(chk, a2, &bargs2)
        })();
        C::local_instances(chk).truncate(insts);
        chk.ctx.mctx_mut().open_locals.truncate(open);
        res
    })
}

/// `mkProjFn ctorVal us params i struct`: the `i`-th field's projection function of the
/// structure applied, or the `Expr.proj` when the structure has no projection functions.
fn mk_proj_fn<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    cv: &slean_term::decl::ConstructorVal,
    us: &[LevelId],
    params: &[ExprId],
    i: u32,
    s: ExprId,
) -> R<ExprId> {
    match C::structure_field_projection(chk, cv.induct, i) {
        Some(pf) => {
            let ls = chk.st.intern_levels(us);
            let f = chk.st.mk_const(pf, ls);
            let f = chk.st.mk_apps(f, params);
            Ok(chk.st.mk_app(f, s))
        }
        None => Ok(chk.st.mk_proj(cv.induct, i, s)),
    }
}

/// `isDefEqExpensive`: the rules after the quick ones and reduction to weak head normal form.
fn is_expr_def_eq_expensive<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
    s: ExprId,
) -> R<bool> {
    when_undef!(is_def_eq_eta(chk, t, s)?);
    when_undef!(is_def_eq_eta(chk, s, t)?);
    if is_def_eq_proj(chk, t, s)? {
        return Ok(true);
    }
    let t2 = whnf_core(chk, t)?;
    let s2 = whnf_core(chk, s)?;
    if t2 != t || s2 != s {
        return is_expr_def_eq_aux(chk, t2, s2);
    }
    when_undef!(crate::offset::is_def_eq_nat(chk, t, s)?);
    when_undef!(is_def_eq_offset(chk, t, s)?);
    when_undef!(crate::float_lit::is_def_eq_float_lit(chk, t, s)?);
    when_undef!(is_def_eq_delta(chk, t, s)?);
    if is_def_eq_eta_struct(chk, t, s)? || is_def_eq_eta_struct(chk, s, t)? {
        return Ok(true);
    }
    let (tk, sk) = (chk.st.expr_view(t), chk.st.expr_view(s));
    if let (ExprView::Const(c1, l1), ExprView::Const(c2, l2)) = (tk, sk) {
        if c1 != c2 {
            return Ok(false);
        }
        let (l1, l2) = (chk.st.levels(l1).to_vec(), chk.st.levels(l2).to_vec());
        return is_list_level_def_eq(chk, &l1, &l2);
    }
    if matches!(tk, ExprView::App(..)) && matches!(sk, ExprView::App(..)) {
        if is_def_eq_app(chk, t, s)? {
            return Ok(true);
        }
        return is_def_eq_app_fallback(chk, t, s);
    }
    when_undef!(is_def_eq_late_special_cases(chk, t, s)?);
    is_def_eq_on_failure(chk, t, s)
}

/// `isDefEqApp t s`
fn is_def_eq_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    let (tf, ta) = spine(chk, t);
    let (sf, sa) = spine(chk, s);
    if let (ExprView::Const(c1, l1), ExprView::Const(c2, l2)) =
        (chk.st.expr_view(tf), chk.st.expr_view(sf))
        && c1 == c2
    {
        let (l1, l2) = (chk.st.levels(l1).to_vec(), chk.st.levels(l2).to_vec());
        return check_point(chk, |chk| {
            Ok(is_def_eq_args(chk, tf, &ta, &sa)? && is_list_level_def_eq(chk, &l1, &l2)?)
        });
    }
    check_point(chk, |chk| {
        Ok(is_expr_def_eq_aux(chk, tf, sf)? && is_def_eq_args(chk, tf, &ta, &sa)?)
    })
}

/// `isDefEqAppFallback t s`
fn is_def_eq_app_fallback<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    if chk.ctx.flags().throw_on_stuck_after_app {
        if is_def_eq_on_failure(chk, t, s)? {
            return Ok(true);
        }
        when_undef!(is_def_eq_late_special_cases(chk, t, s)?);
        return is_def_eq_on_failure(chk, t, s);
    }
    // An `isDefEqStuck` on failure is deferred: the late special cases may still answer. What
    // the failure did is undone back to a checkpoint of the trails: a snapshot copied everything
    // the question had assigned so far, on every call (in one `simp` call, a question as long as
    // the call, that made the failed matches cost as much as the rewrites before them).
    let saved = chk.ctx.mctx().checkpoint();
    let state = C::state_mark(chk);
    let r = match is_def_eq_on_failure(chk, t, s) {
        Ok(b) => Some(b),
        Err(e) if crate::is_stuck(&e) => {
            chk.ctx.mctx_mut().rollback(saved);
            C::state_rollback(chk, state);
            None
        }
        Err(e) => return Err(e),
    };
    if r == Some(true) {
        return Ok(true);
    }
    if is_def_eq_late_special_cases(chk, t, s)? == LB::True {
        return Ok(true);
    }
    if r.is_none() {
        return crate::throw_stuck();
    }
    Ok(false)
}

/// `isDefEqLateSpecialCases t s`
fn is_def_eq_late_special_cases<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
    s: ExprId,
) -> R<LB> {
    match is_def_eq_proj_inst(chk, t, s)? {
        LB::Undef => {}
        r => return Ok(r),
    }
    match is_def_eq_string_lit(chk, t, s)? {
        LB::Undef => {}
        r => return Ok(r),
    }
    Ok(if is_def_eq_unit_like(chk, t, s)? {
        LB::True
    } else {
        LB::Undef
    })
}

/// `isDefEqProjInst t s`
fn is_def_eq_proj_inst<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<LB> {
    if !matches!(
        chk.ctx.config().transparency,
        Transparency::Instances | Transparency::Implicit
    ) {
        return Ok(LB::Undef);
    }
    let t2 = C::unfold_proj_inst(chk, t)?;
    let s2 = C::unfold_proj_inst(chk, s)?;
    if t2.is_some() || s2.is_some() {
        return Ok(LB::of(is_expr_def_eq_aux(
            chk,
            t2.unwrap_or(t),
            s2.unwrap_or(s),
        )?));
    }
    Ok(LB::Undef)
}

/// `isDefEqStringLit t s`
fn is_def_eq_string_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<LB> {
    let is_str = |chk: &Checker<'_, C>, e: ExprId| matches!(chk.st.expr_view(e), ExprView::Str(_));
    let of_list = C::static_name(chk, "String.ofList");
    let is_of_list =
        |chk: &Checker<'_, C>, e: ExprId| const_head(chk, e).is_some_and(|(c, _)| c == of_list);
    if is_str(chk, t) && is_of_list(chk, s) {
        let t2 = chk.expand_string_lit(t)?;
        return Ok(LB::of(is_expr_def_eq_aux(chk, t2, s)?));
    }
    if is_of_list(chk, t) && is_str(chk, s) {
        let s2 = chk.expand_string_lit(s)?;
        return Ok(LB::of(is_expr_def_eq_aux(chk, t, s2)?));
    }
    Ok(LB::Undef)
}

/// `isDefEqUnitLike t s`
fn is_def_eq_unit_like<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    let tt = crate::infer::infer_type(chk, t)?;
    let tt = chk.whnf(tt)?;
    let Some((c, _)) = const_head(chk, tt) else {
        return Ok(false);
    };
    let Some(info) = chk.find_or_load_const(c) else {
        return Ok(false);
    };
    let ConstantInfo::Induct(iv) = &*info else {
        return Ok(false);
    };
    if iv.is_rec || iv.ctors.len() != 1 || iv.num_indices != 0 {
        return Ok(false);
    }
    let ctor = iv.ctors[0];
    let induct = iv.cval.name;
    let Some(ci) = chk.find_or_load_const(ctor) else {
        return Ok(false);
    };
    let ConstantInfo::Ctor(cv) = &*ci else {
        return Ok(false);
    };
    if cv.num_fields != 0 {
        return Ok(false);
    }
    if !use_eta_struct(chk, induct) {
        return Ok(false);
    }
    let st = crate::infer::infer_type(chk, s)?;
    is_expr_def_eq_aux(chk, tt, st)
}

/// `getStuckMVar? e`
pub fn get_stuck_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    match chk.st.expr_view(e) {
        ExprView::MData(_, x) => get_stuck_mvar(chk, x),
        ExprView::Proj(_, _, x) => {
            let w = chk.whnf(x)?;
            get_stuck_mvar(chk, w)
        }
        ExprView::MVar(_) => {
            let e2 = inst(chk, e);
            if is_mvar(chk, e2) {
                Ok(Some(e2))
            } else {
                get_stuck_mvar(chk, e2)
            }
        }
        ExprView::App(..) => {
            let (f, args) = spine(chk, e);
            match chk.st.expr_view(f) {
                ExprView::MVar(_) => {
                    let e2 = inst(chk, e);
                    let f2 = chk.st.app_head(e2);
                    if is_mvar(chk, f2) {
                        Ok(Some(f2))
                    } else {
                        get_stuck_mvar(chk, e2)
                    }
                }
                ExprView::Const(c, _) => {
                    let info = chk.find_or_load_const(c);
                    match info.as_deref() {
                        Some(ConstantInfo::Rec(rv)) => {
                            if rv.k {
                                return Ok(None);
                            }
                            let major =
                                (rv.num_params + rv.num_motives + rv.num_minors + rv.num_indices)
                                    as usize;
                            match args.get(major) {
                                Some(&m) => {
                                    let w = chk.whnf(m)?;
                                    get_stuck_mvar(chk, w)
                                }
                                None => Ok(None),
                            }
                        }
                        Some(ConstantInfo::Quot(qv)) => {
                            let pos = match qv.kind {
                                slean_term::decl::QuotKind::Lift => 5,
                                slean_term::decl::QuotKind::Ind => 4,
                                _ => return Ok(None),
                            };
                            match args.get(pos) {
                                Some(&m) => {
                                    let w = chk.whnf(m)?;
                                    get_stuck_mvar(chk, w)
                                }
                                None => Ok(None),
                            }
                        }
                        _ => {
                            if !has_expr_mvar(chk, e) {
                                return Ok(None);
                            }
                            let Some(pi) = C::projection_info(chk, c) else {
                                // An auxiliary parent projection (diamond inheritance, not
                                // registered as a projection): stuck when its instance is.
                                if let Some((num_params, from_class)) =
                                    C::aux_parent_projection_info(chk, c)
                                    && from_class
                                    && let Some(&major) = args.get(num_params as usize)
                                {
                                    let w = chk.whnf(major)?;
                                    return get_stuck_mvar(chk, w);
                                }
                                return Ok(None);
                            };
                            if !pi.from_class {
                                return Ok(None);
                            }
                            if let Some(&major) = args.get(pi.num_params as usize) {
                                let w = chk.whnf(major)?;
                                if let Some(m) = get_stuck_mvar(chk, w)? {
                                    return Ok(Some(m));
                                }
                            }
                            // `getFunInfo f`: every parameter (no bound).
                            let infos = fun_info(chk, f, usize::MAX)?;
                            for (p, &a) in infos.iter().zip(&args) {
                                if p.bi == BinderInfo::Default
                                    && let Some(m) = get_stuck_mvar(chk, a)?
                                {
                                    return Ok(Some(m));
                                }
                            }
                            Ok(None)
                        }
                    }
                }
                ExprView::Proj(_, _, x) => {
                    let w = chk.whnf(x)?;
                    get_stuck_mvar(chk, w)
                }
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

/// `Meta.synthPending m` (`synthPendingImp`) would run instance synthesis: for any metavariable
/// but a synthetic opaque one whose type may be a class (`isClass?`; a head that may unfold to a
/// class or is not known counts): declined.
pub(crate) fn synth_pending_declines<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) -> R<bool> {
    crate::ensure_mvar(chk, m);
    let Some(d) = chk.ctx.mctx().decl(m) else {
        return Ok(true);
    };
    if d.kind == MVarKind::SyntheticOpaque {
        return Ok(false);
    }
    let cfg = chk.ctx.config();
    if cfg.synth_pending_depth > cfg.max_synth_pending_depth {
        return Ok(false);
    }
    let ty = d.ty;
    if crate::synth::is_class(chk, ty)?.is_some() {
        return Ok(true);
    }
    // `isClass?` answered no only for a head that is not a class and cannot become one.
    let mut t = crate::inst(chk, ty);
    loop {
        match chk.st.expr_view(t) {
            ExprView::Pi(_, _, b, _) | ExprView::MData(_, b) => t = b,
            _ => break,
        }
    }
    let head = chk.st.app_head(t);
    Ok(match chk.st.expr_view(head) {
        ExprView::Sort(_) => false,
        ExprView::Const(c, _) => !matches!(
            chk.find_or_load_const(c).as_deref(),
            Some(
                slean_term::decl::ConstantInfo::Induct(_)
                    | slean_term::decl::ConstantInfo::Axiom(_)
                    | slean_term::decl::ConstantInfo::Ctor(_)
                    | slean_term::decl::ConstantInfo::Rec(_)
                    | slean_term::decl::ConstantInfo::Quot(_)
            )
        ),
        _ => true,
    })
}

/// `unstuckMVar e successK failK`, `synthPending` answering `false` (natural metavariables).
fn unstuck_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    if let Some(m) = get_stuck_mvar(chk, e)? {
        crate::trace(|| format!("stuck on {}", chk.pp(m)));
        let done = C::synth_pending(chk, m)?;
        crate::trace(|| format!("stuck on {}: synthPending {done}", chk.pp(m)));
        if done {
            return Ok(Some(crate::inst(chk, e)));
        }
        // A metavariable of an outer level stuck: type class resolution aborts.
        crate::ensure_mvar(chk, m);
        if chk.ctx.config().is_def_eq_stuck_ex
            && chk
                .ctx
                .mctx()
                .decl(m)
                .is_some_and(|d| d.depth < chk.ctx.mctx().depth)
        {
            return crate::throw_stuck();
        }
    }
    Ok(None)
}

/// `isDefEqOnFailure t s`
fn is_def_eq_on_failure<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    let tracing = C::defeq_tracing(chk);
    if tracing {
        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::OnFailureEnter { t, s });
    }
    let res = (|| -> R<bool> {
        // `unstuckMVar t (fun t => isExprDefEqAux t s) <| unstuckMVar s (fun s => isExprDefEqAux t s)`.
        if let Some(t2) = unstuck_mvar(chk, t)? {
            return is_expr_def_eq_aux(chk, t2, s);
        }
        if let Some(s2) = unstuck_mvar(chk, s)? {
            return is_expr_def_eq_aux(chk, t, s2);
        }
        // `tryUnificationHints t s <||> tryUnificationHints s t`
        if try_unification_hints(chk, t, s)? {
            return Ok(true);
        }
        try_unification_hints(chk, s, t)
    })();
    if tracing {
        let outcome = match &res {
            Ok(true) => crate::synth::SynthTraceOutcome::Ok,
            Ok(false) => crate::synth::SynthTraceOutcome::Fail,
            Err(_) => crate::synth::SynthTraceOutcome::Stuck,
        };
        C::defeq_trace_push(
            chk,
            crate::trace::DefEqTraceEvent::OnFailureExit { outcome },
        );
    }
    res
}

/// `tryUnificationHints t s`: a hint whose pattern matches `t =?= s` at reducible
/// transparency, its constraints then solved.
fn try_unification_hints<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    if C::defeq_tracing(chk) {
        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::HintQuery { t, s });
    }
    if !chk.ctx.config().unification_hints || is_mvar(chk, t) {
        return Ok(false);
    }
    // `getRecordedHints`
    chk.ctx
        .note_recorded_read(crate::RecordedRead::UnificationHints);
    // `withConfigWithKey { iota := false, proj := .no } <| hints.discrTree.getMatch t`: the whole
    // configuration is replaced, so `isDefEqStuckEx` is off there (a stuck key does not throw).
    let mut cfg = chk.ctx.config().with_meta_defaults();
    cfg.iota = false;
    cfg.proj = crate::ProjMode::No;
    let candidates = C::with_config(chk, cfg, |chk| C::unification_hint_candidates(chk, t))?;
    for c in candidates {
        if try_hint_candidate(chk, c, t, s)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `tryUnificationHints.tryCandidate candidate`: the hint's universe parameters and binders as
/// fresh metavariables (`lambdaMetaTelescope`), its pattern matched without hints, its
/// constraints solved, its instance binders synthesized (declined).
fn try_hint_candidate<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: NameId,
    t: ExprId,
    s: ExprId,
) -> R<bool> {
    let tracing = C::defeq_tracing(chk);
    if tracing {
        C::defeq_trace_push(
            chk,
            crate::trace::DefEqTraceEvent::HintCandEnter { name: c, t, s },
        );
    }
    let res = check_point(chk, |chk| {
        let Some(ci) = chk.find_or_load_const(c) else {
            return decline("tryUnificationHints: a hint the environment lacks");
        };
        let lparams: Vec<NameId> = ci.cval().level_params.clone();
        let mut us: Vec<LevelId> = Vec::with_capacity(lparams.len());
        for _ in 0..lparams.len() {
            let l = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            us.push(l);
        }
        let Some(value) = chk.constant_value(c) else {
            return decline("tryUnificationHints: a hint without a value");
        };
        let val = crate::level::instantiate_level_params(chk, value, &lparams, &us);
        // `lambdaMetaTelescope val`
        let mut xs: Vec<ExprId> = Vec::new();
        let mut bis: Vec<BinderInfo> = Vec::new();
        let mut body = val;
        while let ExprView::Lam(_, d, b, bi) = chk.st.expr_view(body) {
            let d = instantiate_rev(chk, d, &xs);
            let lctx = chk.ctx.mctx().current_lctx();
            let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                &mut chk.st,
                d,
                MVarKind::Natural,
                lctx,
                0,
            );
            xs.push(m);
            bis.push(bi);
            body = b;
        }
        let body = instantiate_rev(chk, body, &xs);
        // The pattern, without hints, at reducible transparency (`isDefEqPattern`).
        let mut cfg = chk.ctx.config();
        cfg.unification_hints = false;
        let hint = C::with_config(chk, cfg, |chk| -> R<Option<Vec<(ExprId, ExprId)>>> {
            let Some((pattern, constraints)) = decode_unification_hint(chk, body) else {
                return Ok(None);
            };
            let mut rcfg = chk.ctx.config();
            rcfg.transparency = Transparency::Reducible;
            let ok =
                C::with_config(chk, rcfg, |chk| -> R<bool> {
                    Ok(is_expr_def_eq_aux(chk, pattern.0, t)?
                        && is_expr_def_eq_aux(chk, pattern.1, s)?)
                })?;
            Ok(ok.then_some(constraints))
        })?;
        let Some(constraints) = hint else {
            return Ok(false);
        };
        if C::defeq_tracing(chk) {
            C::defeq_trace_push(
                chk,
                crate::trace::DefEqTraceEvent::HintSucceeded { name: c },
            );
        }
        for (l, r) in constraints {
            if !is_expr_def_eq_aux(chk, l, r)? {
                return Ok(false);
            }
        }
        // `trySynthInstance (← inferType x)`, then `isDefEq x val`: at the current
        // `synthPendingDepth`, as the elaborator synthesizes ([`ArenaCtx::synth_inst_mvar`]).
        for (&x, &bi) in xs.iter().zip(bis.iter()) {
            if bi == BinderInfo::InstImplicit {
                crate::ensure_mvar(chk, x);
                if chk.ctx.mctx().value(x).is_none() {
                    let ok = C::synth_inst_mvar(chk, x)?;
                    if !ok || chk.ctx.mctx().value(x).is_none() {
                        return Ok(false);
                    }
                } else {
                    let ty = crate::infer::infer_type(chk, x)?;
                    let lctx = chk.ctx.mctx().current_lctx();
                    let tmp = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                        &mut chk.st,
                        ty,
                        MVarKind::Natural,
                        lctx,
                        0,
                    );
                    let ok = C::synth_inst_mvar(chk, tmp)?;
                    if !ok || chk.ctx.mctx().value(tmp).is_none() {
                        return Ok(false);
                    }
                    if !is_expr_def_eq_aux(chk, x, tmp)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    });
    if tracing {
        let ta = inst(chk, t);
        let sa = inst(chk, s);
        C::defeq_trace_push(
            chk,
            crate::trace::DefEqTraceEvent::HintCandExit {
                ok: matches!(res, Ok(true)),
                t: ta,
                s: sa,
            },
        );
    }
    res
}

/// `decodeUnificationHint e`: `∀ (_ : l₁ = r₁) … , l = r`, the pattern `l = r` and the
/// constraints in order (`None` for another shape).
fn decode_unification_hint<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mut e: ExprId,
) -> Option<((ExprId, ExprId), Vec<(ExprId, ExprId)>)> {
    let eq = C::static_name(chk, "Eq");
    let decode = |chk: &mut Checker<'_, C>, e: ExprId| -> Option<(ExprId, ExprId)> {
        let (f, args) = spine(chk, e);
        match chk.st.expr_view(f) {
            ExprView::Const(n, _) if n == eq && args.len() == 3 => Some((args[1], args[2])),
            _ => None,
        }
    };
    let mut cs = Vec::new();
    loop {
        match chk.st.expr_view(e) {
            ExprView::Pi(_, d, b, _) => {
                let c = decode(chk, d)?;
                if chk.st.expr(b).loose_bvar_range() > 0 {
                    return None;
                }
                cs.push(c);
                e = b;
            }
            _ => return Some((decode(chk, e)?, cs)),
        }
    }
}

/// `trySynthPending e`: `false` unless instance synthesis would run (declined).
fn try_synth_pending<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<()> {
    if let Some(m) = get_stuck_mvar(chk, e)? {
        // Its answer is discarded (`discard <| trySynthPending a`).
        C::synth_pending(chk, m)?;
    }
    Ok(())
}

/// `isDefEqArgs f args₁ args₂`
pub(crate) fn is_def_eq_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    a1: &[ExprId],
    a2: &[ExprId],
) -> R<bool> {
    if a1.len() != a2.len() {
        return Ok(false);
    }
    let infos = fun_info(chk, f, a1.len())?;
    let flags = chk.ctx.flags();
    let respect = flags.respect_transparency;
    let bump = flags.implicit_bump;
    // `isDefEqArgsFirstPass`
    let mut postponed_implicit = Vec::new();
    let mut postponed_ho = Vec::new();
    for (i, p) in infos.iter().enumerate() {
        let (x, y) = (a1[i], a2[i]);
        if p.dep_ho_out || p.ho_out {
            postponed_ho.push(i);
        } else if p.bi == BinderInfo::Default {
            if p.is_prop
                && !(is_abstracted_unassigned_mvar(chk, x) || is_abstracted_unassigned_mvar(chk, y))
            {
                continue;
            }
            if !is_expr_def_eq_aux(chk, x, y)? {
                return Ok(false);
            }
        } else if is_eta_unassigned_mvar(chk, x) || is_eta_unassigned_mvar(chk, y) {
            let ok = if respect && (p.bi == BinderInfo::InstImplicit || bump) {
                let cfg = implicit_config_traced(chk);
                C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, x, y))?
            } else {
                is_expr_def_eq_aux(chk, x, y)?
            };
            if !ok {
                return Ok(false);
            }
        } else {
            if p.is_prop
                && !(is_abstracted_unassigned_mvar(chk, x) || is_abstracted_unassigned_mvar(chk, y))
            {
                continue;
            }
            postponed_implicit.push(i);
        }
    }
    for i in infos.len()..a1.len() {
        if !is_expr_def_eq_aux(chk, a1[i], a2[i])? {
            return Ok(false);
        }
    }
    for i in postponed_implicit {
        let (x, y) = (a1[i], a2[i]);
        let p = infos[i];
        if p.bi == BinderInfo::InstImplicit {
            try_synth_pending(chk, x)?;
            try_synth_pending(chk, y)?;
        }
        let ok = if respect && (p.bi == BinderInfo::InstImplicit || bump) {
            let cfg = implicit_config_traced(chk);
            C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, x, y))?
        } else if respect {
            is_expr_def_eq_aux(chk, x, y)?
        } else {
            let cfg = infer_type_config(chk.ctx.config());
            C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, x, y))?
        };
        if !ok {
            return Ok(false);
        }
    }
    for i in postponed_ho {
        let (x, y) = (a1[i], a2[i]);
        let p = infos[i];
        let ok = if respect && (p.is_instance || bump) {
            let cfg = implicit_config_traced(chk);
            C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, x, y))?
        } else if !respect && p.is_instance {
            let cfg = infer_type_config(chk.ctx.config());
            C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, x, y))?
        } else {
            is_expr_def_eq_aux(chk, x, y)?
        };
        if !ok {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `isDefEqProj t s`
fn is_def_eq_proj<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    match (chk.st.expr_view(t), chk.st.expr_view(s)) {
        (ExprView::Proj(m, i, x), ExprView::Proj(n, j, y)) => {
            let from_class = C::is_class(chk, m);
            let structs =
                |chk: &mut Checker<'_, C>, f: &dyn Fn(&mut Checker<'_, C>) -> R<bool>| -> R<bool> {
                    if from_class {
                        let cfg = implicit_config_traced(chk);
                        C::with_config(chk, cfg, |chk| f(chk))
                    } else {
                        f(chk)
                    }
                };
            if chk.ctx.config().in_type_class_resolution || !chk.ctx.flags().lazy_proj_delta {
                if !(i == j && m == n) {
                    return Ok(false);
                }
                return structs(chk, &|chk| is_expr_def_eq_aux(chk, x, y));
            }
            if i == j && m == n {
                return structs(chk, &|chk| is_def_eq_proj_delta(chk, x, y, i));
            }
            Ok(false)
        }
        (ExprView::Proj(sn, 0, x), _) => is_def_eq_singleton(chk, sn, x, s),
        (_, ExprView::Proj(sn, 0, y)) => is_def_eq_singleton(chk, sn, y, t),
        _ => Ok(false),
    }
}

/// `isDefEqProj.isDefEqSingleton structName s v`: `(?m …).1 =?= v` as `?m … =?= ⟨v⟩` for a
/// non-recursive structure with one field that is not a class.
fn is_def_eq_singleton<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    sn: NameId,
    s: ExprId,
    v: ExprId,
) -> R<bool> {
    if C::is_class(chk, sn) {
        return Ok(false);
    }
    let Some(info) = chk.find_or_load_const(sn) else {
        return Ok(false);
    };
    let ConstantInfo::Induct(iv) = &*info else {
        return Ok(false);
    };
    if iv.is_rec || iv.ctors.len() != 1 || iv.num_indices != 0 {
        return Ok(false);
    }
    let ctor = iv.ctors[0];
    let Some(ci) = chk.find_or_load_const(ctor) else {
        return Ok(false);
    };
    let ConstantInfo::Ctor(cv) = &*ci else {
        return Ok(false);
    };
    if cv.num_fields != 1 {
        return Ok(false);
    }
    let st = crate::infer::infer_type(chk, s)?;
    let st = chk.whnf(st)?;
    let (stf, starg) = spine(chk, st);
    let ExprView::Const(c, ls) = chk.st.expr_view(stf) else {
        return Ok(false);
    };
    if c != sn {
        return Ok(false);
    }
    let s = chk.whnf(s)?;
    let sf = chk.st.app_head(s);
    if !is_mvar(chk, sf) {
        return Ok(false);
    }
    if !crate::is_assignable(chk, sf) {
        return Ok(false);
    }
    let ctor_e = chk.st.mk_const(ctor, ls);
    let app = chk.st.mk_apps(ctor_e, &starg);
    let app = chk.st.mk_app(app, v);
    process_assignment_prime(chk, s, app)
}

/// `projectCore? e i`: the field of a constructor application.
fn project_core<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, i: u32) -> Option<ExprId> {
    let (f, args) = spine(chk, e);
    let (cv, _) = ctor_of(chk, f)?;
    args.get((cv.num_params + i) as usize).copied()
}

/// What `isDefEqDeltaStep` answers.
enum DeltaStep {
    Eq,
    Unknown,
    Cont(ExprId, ExprId),
    Diff(ExprId, ExprId),
}

/// `isDefEqProjDelta t s i`
fn is_def_eq_proj_delta<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
    s: ExprId,
    i: u32,
) -> R<bool> {
    let mut t = whnf_core(chk, t)?;
    let mut s = whnf_core(chk, s)?;
    if is_def_eq_quick(chk, t, s)? == LB::True {
        return Ok(true);
    }
    loop {
        match is_def_eq_delta_step(chk, t, s)? {
            DeltaStep::Cont(t2, s2) => {
                t = t2;
                s = s2;
            }
            DeltaStep::Eq => return Ok(true),
            DeltaStep::Unknown => break,
            DeltaStep::Diff(t2, s2) => {
                t = t2;
                s = s2;
                break;
            }
        }
    }
    // `tryReduceProjs`
    match (project_core(chk, t, i), project_core(chk, s, i)) {
        (Some(a), Some(b)) => is_expr_def_eq_aux(chk, a, b),
        _ => is_expr_def_eq_aux(chk, t, s),
    }
}

/// `isDeltaCandidate? t`: the definition at `t`'s head, when it may unfold
/// (`getUnfoldableConst?`: a theorem, a constructor, an inductive type, an axiom or any other
/// kind of constant is none).
fn delta_candidate<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
) -> R<Option<(NameId, ReducibilityHints)>> {
    let Some((c, _)) = const_head(chk, t) else {
        return Ok(None);
    };
    let Some(info) = chk.find_or_load_const(c) else {
        // A constant the environment does not have: `getUnfoldableConst?` throws where Meta's
        // does not have it either ([`ArenaCtx::check_unfoldable`]).
        C::check_unfoldable(chk, c)?;
        return Ok(None);
    };
    let ConstantInfo::Defn(d) = &*info else {
        return Ok(None);
    };
    if !C::check_unfoldable(chk, c)? {
        return Ok(None);
    }
    let hints = d.hints;
    Ok(C::unfold_ok(&chk.ctx, &chk.st, &info).then_some((c, hints)))
}

/// `ReducibilityHints.lt a b` (Lean/Declaration.lean): `a` unfolds first, an abbreviation before
/// all and the greater height before the smaller.
fn hints_lt(a: ReducibilityHints, b: ReducibilityHints) -> bool {
    use ReducibilityHints::*;
    match (a, b) {
        (Abbrev, Abbrev) => false,
        (Abbrev, _) => true,
        (Regular(d1), Regular(d2)) => d1 > d2,
        (Regular(_), Opaque) => true,
        _ => false,
    }
}

/// `compare a b` on hints (`ReducibilityHints.compare`).
fn hints_cmp(a: ReducibilityHints, b: ReducibilityHints) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    if hints_lt(a, b) {
        Less
    } else if hints_lt(b, a) {
        Greater
    } else {
        Equal
    }
}

/// `isDefEqDeltaStep t s`
fn is_def_eq_delta_step<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
    s: ExprId,
) -> R<DeltaStep> {
    let k = |chk: &mut Checker<'_, C>, t: ExprId, s: ExprId| -> R<DeltaStep> {
        let t = whnf_core(chk, t)?;
        let s = whnf_core(chk, s)?;
        Ok(match is_def_eq_quick(chk, t, s)? {
            LB::True => DeltaStep::Eq,
            LB::False => DeltaStep::Diff(t, s),
            LB::Undef => DeltaStep::Cont(t, s),
        })
    };
    let unfold_both = |chk: &mut Checker<'_, C>, t: ExprId, s: ExprId| -> R<DeltaStep> {
        match unfold_definition(chk, t)? {
            None => match unfold_definition(chk, s)? {
                None => Ok(DeltaStep::Unknown),
                Some(s) => k(chk, t, s),
            },
            Some(t) => match unfold_definition(chk, s)? {
                None => k(chk, t, s),
                Some(s) => k(chk, t, s),
            },
        }
    };
    let ti = delta_candidate(chk, t)?;
    let si = delta_candidate(chk, s)?;
    let tr = C::defeq_tracing(chk);
    match (ti, si) {
        (None, None) => Ok(DeltaStep::Unknown),
        (Some((tn, _)), None) => {
            if tr {
                C::defeq_trace_push(
                    chk,
                    crate::trace::DefEqTraceEvent::DeltaUnfold {
                        kind: crate::trace::DeltaUnfoldKind::Left,
                        name: tn,
                    },
                );
            }
            match unfold_definition(chk, t)? {
                None => Ok(DeltaStep::Unknown),
                Some(t) => k(chk, t, s),
            }
        }
        (None, Some((sn, _))) => {
            if tr {
                C::defeq_trace_push(
                    chk,
                    crate::trace::DefEqTraceEvent::DeltaUnfold {
                        kind: crate::trace::DeltaUnfoldKind::Right,
                        name: sn,
                    },
                );
            }
            match unfold_definition(chk, s)? {
                None => Ok(DeltaStep::Unknown),
                Some(s) => k(chk, t, s),
            }
        }
        (Some((tn, th)), Some((sn, sh))) => match hints_cmp(th, sh) {
            std::cmp::Ordering::Less => {
                if tr {
                    C::defeq_trace_push(
                        chk,
                        crate::trace::DefEqTraceEvent::DeltaUnfold {
                            kind: crate::trace::DeltaUnfoldKind::Left,
                            name: tn,
                        },
                    );
                }
                match unfold_definition(chk, t)? {
                    None => Ok(DeltaStep::Unknown),
                    Some(t) => k(chk, t, s),
                }
            }
            std::cmp::Ordering::Greater => {
                if tr {
                    C::defeq_trace_push(
                        chk,
                        crate::trace::DefEqTraceEvent::DeltaUnfold {
                            kind: crate::trace::DeltaUnfoldKind::Right,
                            name: sn,
                        },
                    );
                }
                match unfold_definition(chk, s)? {
                    None => Ok(DeltaStep::Unknown),
                    Some(s) => k(chk, t, s),
                }
            }
            std::cmp::Ordering::Equal => {
                if tn == sn
                    && matches!(chk.st.expr_view(t), ExprView::App(..))
                    && matches!(chk.st.expr_view(s), ExprView::App(..))
                    && try_heuristic(chk, t, s)?
                {
                    return Ok(DeltaStep::Eq);
                }
                if tr {
                    C::defeq_trace_push(
                        chk,
                        crate::trace::DefEqTraceEvent::DeltaUnfold {
                            kind: crate::trace::DeltaUnfoldKind::LeftRight,
                            name: tn,
                        },
                    );
                }
                unfold_both(chk, t, s)
            }
        },
    }
}

/// `isNonTrivialRegular info`
fn is_non_trivial_regular<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: NameId) -> R<bool> {
    let Some(info) = chk.find_or_load_const(c) else {
        return Ok(false);
    };
    let ConstantInfo::Defn(d) = &*info else {
        return Ok(false);
    };
    let hints = d.hints;
    match hints {
        ReducibilityHints::Regular(h) => {
            if h > 2 {
                return Ok(true);
            }
            let Some(mut v) = chk.constant_value(c) else {
                return Ok(false);
            };
            loop {
                match chk.st.expr_view(v) {
                    ExprView::MData(_, x) | ExprView::Lam(_, _, x, _) => v = x,
                    _ => break,
                }
            }
            Ok(!is_simple(chk, v, true))
        }
        ReducibilityHints::Abbrev => {
            let Some(pi) = C::projection_info(chk, c) else {
                return Ok(false);
            };
            Ok(pi.from_class
                && chk.ctx.flags().reducible_class_field
                && chk.ctx.config().transparency == Transparency::Reducible)
        }
        ReducibilityHints::Opaque => Ok(false),
    }
}

/// `isNonTrivialRegular.isSimple e allowApp`
fn is_simple<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, allow_app: bool) -> bool {
    match chk.st.expr_view(e) {
        ExprView::BVar(_)
        | ExprView::Sort(_)
        | ExprView::NatSmall(_)
        | ExprView::NatBig(_)
        | ExprView::Str(_)
        | ExprView::FVar(_)
        | ExprView::MVar(_) => true,
        // `isSimple a false && isSimple f allowApp`: an application is simple whatever `allowApp`
        // (the flag reaches only the function's own position).
        ExprView::App(f, a) => is_simple(chk, a, false) && is_simple(chk, f, allow_app),
        ExprView::Proj(_, _, b) => is_simple(chk, b, false),
        ExprView::MData(_, b) => is_simple(chk, b, allow_app),
        _ => false,
    }
}

/// `tryHeuristic t s`: `f a₁ … aₙ =?= f b₁ … bₙ` by the arguments, then the universe levels.
fn try_heuristic<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    let (tf, ta) = spine(chk, t);
    let (sf, sa) = spine(chk, s);
    let ExprView::Const(c, tl) = chk.st.expr_view(tf) else {
        return Ok(false);
    };
    let ExprView::Const(_, sl) = chk.st.expr_view(sf) else {
        return Ok(false);
    };
    let is_defn = chk
        .find_or_load_const(c)
        .is_some_and(|i| matches!(&*i, ConstantInfo::Defn(_)));
    if !is_defn {
        return Ok(false);
    }
    if !(is_non_trivial_regular(chk, c)? || C::is_matcher(chk, c))
        && !(has_expr_mvar(chk, t) || has_expr_mvar(chk, s))
    {
        return Ok(false);
    }
    let (tl, sl) = (chk.st.levels(tl).to_vec(), chk.st.levels(sl).to_vec());
    let tracing = C::defeq_tracing(chk);
    if tracing {
        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::DeltaEnter { t, s });
    }
    let res = check_point(chk, |chk| {
        Ok(is_def_eq_args(chk, tf, &ta, &sa)? && is_list_level_def_eq(chk, &tl, &sl)?)
    });
    if tracing {
        let outcome = match &res {
            Ok(true) => crate::synth::SynthTraceOutcome::Ok,
            Ok(false) => crate::synth::SynthTraceOutcome::Fail,
            Err(_) => crate::synth::SynthTraceOutcome::Stuck,
        };
        C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::DeltaExit { outcome });
    }
    res
}

/// `isDefEqDelta t s` and the strategies it picks between (`unfoldBothDefEq`,
/// `unfoldNonProjFnDefEq`, `unfoldReducibleDefEq`, `unfoldDefEq`, `unfoldComparingHeadsDefEq`).
fn is_def_eq_delta<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<LB> {
    let ti = delta_candidate(chk, t)?;
    let si = delta_candidate(chk, s)?;
    match (ti, si) {
        (None, None) => Ok(LB::Undef),
        (Some((tn, _)), None) => match unfold_definition(chk, t)? {
            None => Ok(LB::Undef),
            Some(t) => {
                if C::defeq_tracing(chk) {
                    C::defeq_trace_push(
                        chk,
                        crate::trace::DefEqTraceEvent::DeltaUnfold {
                            kind: crate::trace::DeltaUnfoldKind::Left,
                            name: tn,
                        },
                    );
                }
                Ok(LB::of(is_expr_def_eq_aux(chk, t, s)?))
            }
        },
        (None, Some((sn, _))) => match unfold_definition(chk, s)? {
            None => Ok(LB::Undef),
            Some(s) => {
                if C::defeq_tracing(chk) {
                    C::defeq_trace_push(
                        chk,
                        crate::trace::DefEqTraceEvent::DeltaUnfold {
                            kind: crate::trace::DeltaUnfoldKind::Right,
                            name: sn,
                        },
                    );
                }
                Ok(LB::of(is_expr_def_eq_aux(chk, t, s)?))
            }
        },
        (Some((tn, th)), Some((sn, sh))) => {
            if tn == sn {
                unfold_both_def_eq(chk, tn, t, s)
            } else {
                unfold_non_proj_fn_def_eq(chk, (tn, th), (sn, sh), t, s)
            }
        }
    }
}

/// `unfold e failK successK` where both continuations compare: the comparison of the unfolded
/// term, or `failK`.
fn unfold_then<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    fail: impl FnOnce(&mut Checker<'_, C>) -> R<LB>,
    success: impl FnOnce(&mut Checker<'_, C>, ExprId) -> R<LB>,
) -> R<LB> {
    match unfold_definition(chk, e)? {
        Some(x) => success(chk, x),
        None => fail(chk),
    }
}

/// `unfoldBothDefEq fn t s`
fn unfold_both_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    name: NameId,
    t: ExprId,
    s: ExprId,
) -> R<LB> {
    match (chk.st.expr_view(t), chk.st.expr_view(s)) {
        (ExprView::Const(_, l1), ExprView::Const(_, l2)) => {
            let (l1, l2) = (chk.st.levels(l1).to_vec(), chk.st.levels(l2).to_vec());
            if is_list_level_def_eq(chk, &l1, &l2)? {
                return Ok(LB::True);
            }
            if C::defeq_tracing(chk) {
                C::defeq_trace_push(
                    chk,
                    crate::trace::DefEqTraceEvent::DeltaUnfold {
                        kind: crate::trace::DeltaUnfoldKind::LeftRight,
                        name,
                    },
                );
            }
            unfold_then(
                chk,
                t,
                |_| Ok(LB::Undef),
                |chk, t| {
                    unfold_then(
                        chk,
                        s,
                        |_| Ok(LB::Undef),
                        |chk, s| Ok(LB::of(is_expr_def_eq_aux(chk, t, s)?)),
                    )
                },
            )
        }
        (ExprView::App(..), ExprView::App(..)) => {
            if try_heuristic(chk, t, s)? {
                return Ok(LB::True);
            }
            if C::defeq_tracing(chk) {
                C::defeq_trace_push(
                    chk,
                    crate::trace::DefEqTraceEvent::DeltaUnfold {
                        kind: crate::trace::DeltaUnfoldKind::LeftRight,
                        name,
                    },
                );
            }
            unfold_then(
                chk,
                t,
                |chk| {
                    unfold_then(
                        chk,
                        s,
                        |_| Ok(LB::Undef),
                        |chk, s| Ok(LB::of(is_expr_def_eq_aux(chk, t, s)?)),
                    )
                },
                |chk, t| {
                    unfold_then(
                        chk,
                        s,
                        |chk| Ok(LB::of(is_expr_def_eq_aux(chk, t, s)?)),
                        |chk, s| Ok(LB::of(is_expr_def_eq_aux(chk, t, s)?)),
                    )
                },
            )
        }
        _ => Ok(LB::False),
    }
}

fn same_head_symbol<C: ArenaCtx>(chk: &Checker<'_, C>, t: ExprId, s: ExprId) -> bool {
    match (const_head(chk, t), const_head(chk, s)) {
        (Some((a, _)), Some((b, _))) => a == b,
        _ => false,
    }
}

/// `unfoldComparingHeadsDefEq tInfo sInfo t s`
fn unfold_comparing_heads<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<LB> {
    match unfold_definition(chk, t)? {
        None => match unfold_definition(chk, s)? {
            None => Ok(LB::Undef),
            Some(s2) => Ok(LB::of(is_expr_def_eq_aux(chk, t, s2)?)),
        },
        Some(t2) => {
            if same_head_symbol(chk, t2, s) {
                return Ok(LB::of(is_expr_def_eq_aux(chk, t2, s)?));
            }
            match unfold_definition(chk, s)? {
                None => Ok(LB::of(is_expr_def_eq_aux(chk, t2, s)?)),
                Some(s2) => {
                    if same_head_symbol(chk, t, s2) {
                        Ok(LB::of(is_expr_def_eq_aux(chk, t, s2)?))
                    } else {
                        Ok(LB::of(is_expr_def_eq_aux(chk, t2, s2)?))
                    }
                }
            }
        }
    }
}

/// `unfoldDefEq tInfo sInfo t s`
fn unfold_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    th: ReducibilityHints,
    sh: ReducibilityHints,
    t: ExprId,
    s: ExprId,
) -> R<LB> {
    if !has_expr_mvar(chk, t) && !has_expr_mvar(chk, s) {
        if hints_lt(th, sh) {
            return unfold_then(
                chk,
                t,
                |chk| unfold_comparing_heads(chk, t, s),
                |chk, t2| Ok(LB::of(is_expr_def_eq_aux(chk, t2, s)?)),
            );
        }
        if hints_lt(sh, th) {
            return unfold_then(
                chk,
                s,
                |chk| unfold_comparing_heads(chk, t, s),
                |chk, s2| Ok(LB::of(is_expr_def_eq_aux(chk, t, s2)?)),
            );
        }
    }
    unfold_comparing_heads(chk, t, s)
}

/// `unfoldReducibleDefEq tInfo sInfo t s`
fn unfold_reducible_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    (tn, th): (NameId, ReducibilityHints),
    (sn, sh): (NameId, ReducibilityHints),
    t: ExprId,
    s: ExprId,
) -> R<LB> {
    if chk.ctx.config().transparency == Transparency::Reducible {
        return unfold_def_eq(chk, th, sh, t, s);
    }
    let tr = C::is_reducible(chk, tn);
    let sr = C::is_reducible(chk, sn);
    if tr && !sr {
        return unfold_then(
            chk,
            t,
            |chk| unfold_def_eq(chk, th, sh, t, s),
            |chk, t2| Ok(LB::of(is_expr_def_eq_aux(chk, t2, s)?)),
        );
    }
    if !tr && sr {
        return unfold_then(
            chk,
            s,
            |chk| unfold_def_eq(chk, th, sh, t, s),
            |chk, s2| Ok(LB::of(is_expr_def_eq_aux(chk, t, s2)?)),
        );
    }
    unfold_def_eq(chk, th, sh, t, s)
}

/// `unfoldNonProjFnDefEq.packedInstanceOf? projInfo? e declName`
fn packed_instance_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    proj: Option<crate::ProjInfo>,
    e: ExprId,
    decl: NameId,
) -> R<Option<ExprId>> {
    let Some(p) = proj else {
        return Ok(None);
    };
    if !p.from_class {
        return Ok(None);
    }
    let Some(e) = unfold_definition(chk, e)? else {
        return Ok(None);
    };
    let e = whnf_core(chk, e)?;
    let Some((c, _)) = const_head(chk, e) else {
        return Ok(None);
    };
    if c == decl {
        return Ok(Some(e));
    }
    let p2 = C::projection_info(chk, c);
    packed_instance_of(chk, p2, e, decl)
}

/// `unfoldNonProjFnDefEq tInfo sInfo t s`
fn unfold_non_proj_fn_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ti: (NameId, ReducibilityHints),
    si: (NameId, ReducibilityHints),
    t: ExprId,
    s: ExprId,
) -> R<LB> {
    let tp = C::projection_info(chk, ti.0);
    let sp = C::projection_info(chk, si.0);
    if let Some(t2) = packed_instance_of(chk, tp, t, si.0)? {
        return Ok(LB::of(is_expr_def_eq_aux(chk, t2, s)?));
    }
    if let Some(s2) = packed_instance_of(chk, sp, s, ti.0)? {
        return Ok(LB::of(is_expr_def_eq_aux(chk, t, s2)?));
    }
    match (tp, sp) {
        (Some(_), None) => unfold_then(
            chk,
            s,
            |chk| unfold_def_eq(chk, ti.1, si.1, t, s),
            |chk, s2| Ok(LB::of(is_expr_def_eq_aux(chk, t, s2)?)),
        ),
        (None, Some(_)) => unfold_then(
            chk,
            t,
            |chk| unfold_def_eq(chk, ti.1, si.1, t, s),
            |chk, t2| Ok(LB::of(is_expr_def_eq_aux(chk, t2, s)?)),
        ),
        _ => unfold_reducible_def_eq(chk, ti, si, t, s),
    }
}
