//! Meta's universe level unifier (`isLevelDefEqAux`, Lean v4.36.0's `src/Lean/Meta/LevelDefEq.lean`
//! and `decLevel?` of `src/Lean/Meta/DecLevel.lean`; Copyright (c) 2019 Microsoft Corporation,
//! Apache 2.0) over the native metavariable context. What would make a fresh universe
//! metavariable (`solveSelfMax`, `decLevel?` of one) or postpone a constraint declines.

use crate::Checker;
use crate::{
    ArenaCtx, Config, Flags, MCtx, ProjInfo, ProjMode, ReduceCtx, Transparency, inst_level,
};
use slean_kernel::R;
use slean_term::{
    ExprId, ExprView, LevelId, LevelView, MDataId, NameId, NameView, Terms as _, TermsMut as _,
};

/// One trace event emitted by `run_level_def_eq` when `trace.Meta.isLevelDefEq*` is enabled
/// (spec 023 FR79), replayed into Lean's `TraceState` by `slean-lean::meta::level_def_eq`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LevelTraceEvent {
    /// Entry into `withTraceNode `Meta.isLevelDefEq "{lhs} =?= {rhs}"` (after stripping outer
    /// `succ`s).
    Enter {
        /// Left-hand universe level before instantiation/normalization.
        lhs: LevelId,
        /// Right-hand universe level before instantiation/normalization.
        rhs: LevelId,
    },
    /// Matching exit of the innermost open `Enter` node (`Some(b)` for a boolean result, `None` on
    /// a stuck exception).
    Exit {
        /// Result of the `isLevelDefEqAuxImpl` step, or `None` if it threw `isDefEqStuck`.
        ok: Option<bool>,
    },
    /// `trace[Meta.isLevelDefEq.step] "{prefix}{lhs} := {rhs}"`.
    Step {
        /// Prefix matching Lean's exact trace text (`""`, `"decAux?, "`, `"solveSelfMax: "`,
        /// `"tryApproxSelfMax "`, `"tryApproxMaxMax "`).
        prefix: &'static str,
        /// Level metavariable being assigned.
        lhs: LevelId,
        /// Assigned value.
        rhs: LevelId,
    },
    /// `trace[Meta.isLevelDefEq.stuck] "{lhs} =?= {rhs}"` (both postponed and stuck-exception
    /// constraints).
    Stuck {
        /// Left-hand universe level.
        lhs: LevelId,
        /// Right-hand universe level.
        rhs: LevelId,
    },
}

/// Whether `l`, its assigned universe metavariables instantiated, has a `max` or an `imax`.
pub(crate) fn has_max<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> bool {
    let mut l = crate::inst_level(chk, l);
    loop {
        match chk.st.level_view(l) {
            LevelView::Succ(a) => l = a,
            LevelView::Max(..) | LevelView::IMax(..) => return true,
            _ => return false,
        }
    }
}

/// `Level.getLevelOffset`: `l` without its `succ`s.
fn level_offset<C: ArenaCtx>(chk: &Checker<'_, C>, mut l: LevelId) -> LevelId {
    while let LevelView::Succ(a) = chk.st.level_view(l) {
        l = a;
    }
    l
}

/// `Level.getOffset`: the number of `succ`s.
fn offset<C: ArenaCtx>(chk: &Checker<'_, C>, mut l: LevelId) -> u32 {
    let mut k = 0;
    while let LevelView::Succ(a) = chk.st.level_view(l) {
        l = a;
        k += 1;
    }
    k
}

/// `Level.occurs u v`: `u` is a subterm of `v`.
pub(crate) fn occurs<C: ArenaCtx>(chk: &Checker<'_, C>, u: LevelId, v: LevelId) -> bool {
    if u == v {
        return true;
    }
    match chk.st.level_view(v) {
        LevelView::Succ(a) => occurs(chk, u, a),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => occurs(chk, u, a) || occurs(chk, u, b),
        _ => false,
    }
}

/// `strictOccursMax lvl v`: `lvl` occurs in `max u₁ … uₙ` but is none of the `uᵢ`.
fn strict_occurs_max<C: ArenaCtx>(chk: &Checker<'_, C>, lvl: LevelId, v: LevelId) -> bool {
    fn visit<C: ArenaCtx>(chk: &Checker<'_, C>, lvl: LevelId, v: LevelId) -> bool {
        match chk.st.level_view(v) {
            LevelView::Max(a, b) => visit(chk, lvl, a) || visit(chk, lvl, b),
            _ => v != lvl && occurs(chk, lvl, v),
        }
    }
    match chk.st.level_view(v) {
        LevelView::Max(a, b) => visit(chk, lvl, a) || visit(chk, lvl, b),
        _ => false,
    }
}

fn is_mvar<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    matches!(chk.st.level_view(l), LevelView::MVar(_))
}

/// `hasAssignableLevelMVar l`
fn has_assignable<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> bool {
    if !chk.st.level(l).has_mvar() {
        return false;
    }
    match chk.st.level_view(l) {
        LevelView::MVar(_) => {
            crate::ensure_level_mvar(chk, l);
            chk.ctx.mctx().level_assignable(l)
        }
        LevelView::Succ(a) => has_assignable(chk, a),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            has_assignable(chk, a) || has_assignable(chk, b)
        }
        _ => false,
    }
}

/// `decAux? v` (Lean/Meta/DecLevel.lean): `v` minus one, when that is a level. Assigns a fresh
/// `?u` (`v := succ ?u`) only when `can_assign_mvars` is true — recursive calls under `max`/`imax`
/// pass `false` because `max ?u 1` is not equivalent to `max (?v + 1) 1`.
fn dec_level_aux<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    v: LevelId,
    can_assign_mvars: bool,
    mut trace: Option<&mut Vec<LevelTraceEvent>>,
) -> R<Option<LevelId>> {
    let v = inst_level(chk, v);
    match chk.st.level_view(v) {
        LevelView::Zero | LevelView::Param(_) => Ok(None),
        LevelView::Succ(a) => Ok(Some(a)),
        LevelView::MVar(_) => {
            crate::ensure_level_mvar(chk, v);
            if !can_assign_mvars || !chk.ctx.mctx().level_assignable(v) {
                return Ok(None);
            }
            let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let succ_u = chk.st.intern_level(LevelView::Succ(u));
            if let Some(tr) = trace.as_deref_mut() {
                tr.push(LevelTraceEvent::Step {
                    prefix: "decAux?, ",
                    lhs: v,
                    rhs: succ_u,
                });
            }
            chk.ctx.mctx_mut().assign_level(v, succ_u);
            Ok(Some(u))
        }
        // `decAux?`: both sides decremented with `canAssignMVars := false` (`mkLevelMax'`);
        // `imax u v` is `max u v` once `v` decrements.
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            let Some(a) = dec_level_aux(chk, a, false, trace.as_deref_mut())? else {
                return Ok(None);
            };
            let Some(b) = dec_level_aux(chk, b, false, trace)? else {
                return Ok(None);
            };
            Ok(Some(mk_level_max_prime(chk, a, b)))
        }
    }
}

/// `decLevel? v` (Lean/Meta/DecLevel.lean): rolls back `mctx` when `decAux?` returns `none`.
pub(crate) fn dec_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, v: LevelId) -> R<Option<LevelId>> {
    dec_level_traced(chk, v, None)
}

fn dec_level_traced<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    v: LevelId,
    trace: Option<&mut Vec<LevelTraceEvent>>,
) -> R<Option<LevelId>> {
    let cp = chk.ctx.mctx().checkpoint();
    match dec_level_aux(chk, v, true, trace)? {
        Some(u) => Ok(Some(u)),
        None => {
            chk.ctx.mctx_mut().rollback(cp);
            Ok(None)
        }
    }
}

/// `Level.isExplicit`: `succ^n zero`.
fn is_explicit<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    matches!(chk.st.level_view(level_offset(chk, l)), LevelView::Zero)
}

fn is_zero<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    matches!(chk.st.level_view(l), LevelView::Zero)
}

/// `Level.isNeverZero`
pub(crate) fn is_never_zero<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    match chk.st.level_view(l) {
        LevelView::Succ(_) => true,
        LevelView::Max(a, b) => is_never_zero(chk, a) || is_never_zero(chk, b),
        LevelView::IMax(_, b) => is_never_zero(chk, b),
        _ => false,
    }
}

/// C++ `mk_max` (the kernel's `max` with its simplifications): what `instantiateMVars` and
/// `instantiateLevelMVars` (`lean_instantiate_*_mvars`) rebuild a changed `max` with.
pub(crate) fn mk_max_kernel<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l1: LevelId,
    l2: LevelId,
) -> LevelId {
    if is_explicit(chk, l1) && is_explicit(chk, l2) {
        return if offset(chk, l1) >= offset(chk, l2) {
            l1
        } else {
            l2
        };
    }
    if l1 == l2 {
        return l1;
    }
    if is_zero(chk, l1) {
        return l2;
    }
    if is_zero(chk, l2) {
        return l1;
    }
    if let LevelView::Max(a, b) = chk.st.level_view(l2)
        && (a == l1 || b == l1)
    {
        return l2;
    }
    if let LevelView::Max(a, b) = chk.st.level_view(l1)
        && (a == l2 || b == l2)
    {
        return l1;
    }
    if level_offset(chk, l1) == level_offset(chk, l2) {
        return if offset(chk, l1) > offset(chk, l2) {
            l1
        } else {
            l2
        };
    }
    chk.st.mk_max(l1, l2)
}

/// C++ `mk_imax` (the kernel's `imax` with its simplifications), for `instantiateMVars`.
pub(crate) fn mk_imax_kernel<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l1: LevelId,
    l2: LevelId,
) -> LevelId {
    if is_never_zero(chk, l2) {
        return mk_max_kernel(chk, l1, l2);
    }
    let one = chk.st.mk_succ(LevelId::ZERO);
    if is_zero(chk, l2) || is_zero(chk, l1) || l1 == one {
        return l2;
    }
    if l1 == l2 {
        return l1;
    }
    chk.st.mk_imax(l1, l2)
}

/// `Level.instantiateParams u ps ls` (`substParams`, `src/Lean/Level.lean`): a node with a
/// parameter is rebuilt, a `max` or `imax` with the cheap simplifications whether or not its
/// sides changed (`updateMax!`/`updateIMax!`: `simpLevelMax'`, `mkLevelMax'`).
pub(crate) fn instantiate_params<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    u: LevelId,
    ps: &[NameId],
    ls: &[LevelId],
) -> LevelId {
    if !chk.st.level(u).has_param() {
        return u;
    }
    match chk.st.level_view(u) {
        LevelView::Succ(v) => {
            let v2 = instantiate_params(chk, v, ps, ls);
            if v2 == v { u } else { chk.st.mk_succ(v2) }
        }
        // `updateMax!`/`updateIMax!`: `mkLevelMax'`, or `simpLevelMax'` keeping the level when
        // neither side changed (the same level).
        LevelView::Max(a, b) => {
            let (a, b) = (
                instantiate_params(chk, a, ps, ls),
                instantiate_params(chk, b, ps, ls),
            );
            mk_level_max_prime(chk, a, b)
        }
        LevelView::IMax(a, b) => {
            let (a, b) = (
                instantiate_params(chk, a, ps, ls),
                instantiate_params(chk, b, ps, ls),
            );
            mk_level_imax_prime(chk, a, b)
        }
        // `getParamSubst ps ls n`: the first `ps[i] == n` with an `ls[i]`.
        LevelView::Param(n) => match ps.iter().position(|&p| p == n) {
            Some(i) if i < ls.len() => ls[i],
            _ => u,
        },
        _ => u,
    }
}

/// `Expr.instantiateLevelParams e ps ls` (`instantiateLevelParamsCore`): the universes of
/// every sort and constant with a parameter by [`instantiate_params`]. A term whose universes do
/// not change is kept as it is (`update*!`).
pub(crate) fn instantiate_level_params<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    ps: &[NameId],
    ls: &[LevelId],
) -> ExprId {
    fn go<C: ArenaCtx>(
        chk: &mut Checker<'_, C>,
        e: ExprId,
        ps: &[NameId],
        ls: &[LevelId],
        memo: &mut crate::LazyMemo,
    ) -> ExprId {
        if !chk.st.expr(e).has_level_param() {
            return e;
        }
        if let Some(r) = memo.get(e) {
            return r;
        }
        let r = match chk.st.expr_view(e) {
            ExprView::Sort(l) => {
                let l2 = instantiate_params(chk, l, ps, ls);
                if l2 == l { e } else { chk.st.mk_sort(l2) }
            }
            ExprView::Const(c, us) => {
                let v: Vec<LevelId> = chk.st.levels(us).to_vec();
                let w: Vec<LevelId> = v
                    .iter()
                    .map(|&l| instantiate_params(chk, l, ps, ls))
                    .collect();
                if w == v {
                    e
                } else {
                    let us = chk.st.intern_levels(&w);
                    chk.st.mk_const(c, us)
                }
            }
            ExprView::App(f, a) => {
                let (f2, a2) = (go(chk, f, ps, ls, memo), go(chk, a, ps, ls, memo));
                if (f2, a2) == (f, a) {
                    e
                } else {
                    chk.st.mk_app(f2, a2)
                }
            }
            ExprView::Lam(n, t, b, bi) => {
                let (t2, b2) = (go(chk, t, ps, ls, memo), go(chk, b, ps, ls, memo));
                if (t2, b2) == (t, b) {
                    e
                } else {
                    chk.st.mk_lam(n, t2, b2, bi)
                }
            }
            ExprView::Pi(n, t, b, bi) => {
                let (t2, b2) = (go(chk, t, ps, ls, memo), go(chk, b, ps, ls, memo));
                if (t2, b2) == (t, b) {
                    e
                } else {
                    chk.st.mk_pi(n, t2, b2, bi)
                }
            }
            ExprView::Let(n, t, v, b, nd) => {
                let (t2, v2, b2) = (
                    go(chk, t, ps, ls, memo),
                    go(chk, v, ps, ls, memo),
                    go(chk, b, ps, ls, memo),
                );
                if (t2, v2, b2) == (t, v, b) {
                    e
                } else {
                    chk.st.mk_let(n, t2, v2, b2, nd)
                }
            }
            ExprView::MData(m, x) => {
                let x2 = go(chk, x, ps, ls, memo);
                if x2 == x { e } else { chk.st.mk_mdata(m, x2) }
            }
            ExprView::Proj(sn, i, x) => {
                let x2 = go(chk, x, ps, ls, memo);
                if x2 == x {
                    e
                } else {
                    chk.st.mk_proj(sn, i, x2)
                }
            }
            _ => e,
        };
        memo.insert(e, r);
        r
    }
    if ps.is_empty() || ls.is_empty() || !chk.st.expr(e).has_level_param() {
        return e;
    }
    // The store keeps the results.
    let ps_raw: Vec<u32> = ps.iter().map(|p| p.raw()).collect();
    let ls_raw: Vec<u32> = ls.iter().map(|l| l.raw()).collect();
    let kind = slean_term::Subst::MetaLParams;
    if let Some(r) = chk
        .st
        .subst_memo()
        .and_then(|m| m.get(e, kind, &ps_raw, &ls_raw))
    {
        return r;
    }
    let r = go(chk, e, ps, ls, &mut crate::LazyMemo::new());
    if let Some(m) = chk.st.subst_memo() {
        m.insert(e, kind, &ps_raw, &ls_raw, r);
    }
    r
}

/// `mkLevelIMax' u v` (the kernel's [`slean_kernel::mk_level_imax_prime`]).
pub(crate) fn mk_level_imax_prime<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    u: LevelId,
    v: LevelId,
) -> LevelId {
    slean_kernel::mk_level_imax_prime(&mut chk.st, u, v)
}

/// `mkLevelMax' u v` (`mkLevelMaxCore`'s cheap simplifications, else `max u v`: the kernel's
/// [`slean_kernel::mk_level_max_prime`]).
pub(crate) fn mk_level_max_prime<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    u: LevelId,
    v: LevelId,
) -> LevelId {
    slean_kernel::mk_level_max_prime(&mut chk.st, u, v)
}

/// The `LBool` of `solve`.
enum LB {
    True,
    False,
    Undef,
}

/// `mkMaxArgsDiff mvar (max u_1 ... mvar ... u_n) acc` => `max acc u_1 ... u_n`
/// (Lean/Meta/LevelDefEq.lean).
fn mk_max_args_diff<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: LevelId,
    v: LevelId,
    acc: LevelId,
) -> LevelId {
    match chk.st.level_view(v) {
        LevelView::Max(a, b) => {
            let acc = mk_max_args_diff(chk, mvar, a, acc);
            mk_max_args_diff(chk, mvar, b, acc)
        }
        LevelView::MVar(_) if v == mvar => acc,
        _ => mk_level_max_prime(chk, acc, v),
    }
}

/// `solveSelfMax mvar v`: solves `?m =?= max ?m v` by assigning `?m := max ?n (v \ {?m})`
/// (Lean/Meta/LevelDefEq.lean).
fn solve_self_max<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: LevelId,
    v: LevelId,
    trace: Option<&mut Vec<LevelTraceEvent>>,
) {
    let n = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
    let v_prime = mk_max_args_diff(chk, mvar, v, n);
    if let Some(tr) = trace {
        tr.push(LevelTraceEvent::Step {
            prefix: "solveSelfMax: ",
            lhs: mvar,
            rhs: v_prime,
        });
    }
    chk.ctx.mctx_mut().assign_level(mvar, v_prime);
}

/// `tryApproxSelfMax u v`: solves `u =?= max u ?m` as `?m := u` (Lean/Meta/LevelDefEq.lean).
fn try_approx_self_max<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    u: LevelId,
    v: LevelId,
    trace: Option<&mut Vec<LevelTraceEvent>>,
) -> bool {
    let LevelView::Max(a, b) = chk.st.level_view(v) else {
        return false;
    };
    let (v_other, mvar) = if is_mvar(chk, b) {
        (a, b)
    } else if is_mvar(chk, a) {
        (b, a)
    } else {
        return false;
    };
    if u == v_other {
        if let Some(tr) = trace {
            tr.push(LevelTraceEvent::Step {
                prefix: "tryApproxSelfMax ",
                lhs: mvar,
                rhs: u,
            });
        }
        chk.ctx.mctx_mut().assign_level(mvar, u);
        true
    } else {
        false
    }
}

/// `tryApproxMaxMax u v`: solves `max u1 u2 =?= max u1 ?m` as `?m := u2` (Lean/Meta/LevelDefEq.lean).
fn try_approx_max_max<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    u: LevelId,
    v: LevelId,
    trace: Option<&mut Vec<LevelTraceEvent>>,
) -> bool {
    let (LevelView::Max(u1, u2), LevelView::Max(a, b)) =
        (chk.st.level_view(u), chk.st.level_view(v))
    else {
        return false;
    };
    let (v_other, mvar) = if is_mvar(chk, b) {
        (a, b)
    } else if is_mvar(chk, a) {
        (b, a)
    } else {
        return false;
    };
    if u1 == v_other {
        if let Some(tr) = trace {
            tr.push(LevelTraceEvent::Step {
                prefix: "tryApproxMaxMax ",
                lhs: mvar,
                rhs: u2,
            });
        }
        chk.ctx.mctx_mut().assign_level(mvar, u2);
        true
    } else if u2 == v_other {
        if let Some(tr) = trace {
            tr.push(LevelTraceEvent::Step {
                prefix: "tryApproxMaxMax ",
                lhs: mvar,
                rhs: u1,
            });
        }
        chk.ctx.mctx_mut().assign_level(mvar, u1);
        true
    } else {
        false
    }
}

/// `solve u v`
fn solve<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    u: LevelId,
    v: LevelId,
    mut trace: Option<&mut Vec<LevelTraceEvent>>,
) -> R<LB> {
    match (chk.st.level_view(u), chk.st.level_view(v)) {
        (LevelView::MVar(_), _) => {
            crate::ensure_level_mvar(chk, u);
            if chk.ctx.mctx().level_read_only(u) {
                return Ok(LB::Undef);
            }
            if is_mvar(chk, v) {
                crate::ensure_level_mvar(chk, v);
                if chk.ctx.mctx().level_depth(v) > chk.ctx.mctx().level_depth(u) {
                    if let Some(tr) = trace {
                        tr.push(LevelTraceEvent::Step {
                            prefix: "",
                            lhs: v,
                            rhs: u,
                        });
                    }
                    chk.ctx.mctx_mut().assign_level(v, u);
                    return Ok(LB::True);
                }
            }
            if !occurs(chk, u, v) {
                if let Some(tr) = trace {
                    tr.push(LevelTraceEvent::Step {
                        prefix: "",
                        lhs: u,
                        rhs: v,
                    });
                }
                chk.ctx.mctx_mut().assign_level(u, v);
                return Ok(LB::True);
            }
            if matches!(chk.st.level_view(v), LevelView::Max(..)) && !strict_occurs_max(chk, u, v) {
                solve_self_max(chk, u, v, trace);
                return Ok(LB::True);
            }
            Ok(LB::Undef)
        }
        (_, LevelView::MVar(_)) => Ok(LB::Undef),
        (LevelView::Zero, LevelView::Max(v1, v2)) => {
            let z = chk.st.intern_level(LevelView::Zero);
            Ok(
                if is_level_def_eq_inner(chk, z, v1, trace.as_deref_mut())?
                    && is_level_def_eq_inner(chk, z, v2, trace)?
                {
                    LB::True
                } else {
                    LB::False
                },
            )
        }
        (LevelView::Zero, LevelView::IMax(_, v2)) => {
            let z = chk.st.intern_level(LevelView::Zero);
            Ok(if is_level_def_eq_inner(chk, z, v2, trace)? {
                LB::True
            } else {
                LB::False
            })
        }
        (LevelView::Zero, LevelView::Succ(_)) => Ok(LB::False),
        (LevelView::Succ(u1), _) => {
            if matches!(chk.st.level_view(v), LevelView::Param(_)) {
                return Ok(LB::False);
            }
            if is_mvar(chk, u1) && occurs(chk, u1, v) {
                return Ok(LB::Undef);
            }
            match dec_level_traced(chk, v, trace.as_deref_mut())? {
                Some(v) => Ok(if is_level_def_eq_inner(chk, u1, v, trace)? {
                    LB::True
                } else {
                    LB::False
                }),
                None => Ok(LB::Undef),
            }
        }
        _ => {
            if chk.ctx.config().univ_approx() {
                if try_approx_self_max(chk, u, v, trace.as_deref_mut())
                    || try_approx_max_max(chk, u, v, trace)
                {
                    return Ok(LB::True);
                }
            }
            Ok(LB::Undef)
        }
    }
}

/// `isLevelDefEqAux lhs rhs`
pub(crate) fn is_level_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    lhs: LevelId,
    rhs: LevelId,
) -> R<bool> {
    if C::defeq_tracing(chk) {
        let mut buf = Vec::new();
        let r = is_level_def_eq_inner(chk, lhs, rhs, Some(&mut buf));
        for ev in buf {
            C::level_trace_push(chk, ev);
        }
        return r;
    }
    is_level_def_eq_inner(chk, lhs, rhs, None)
}

fn is_level_def_eq_inner<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mut lhs: LevelId,
    mut rhs: LevelId,
    mut trace: Option<&mut Vec<LevelTraceEvent>>,
) -> R<bool> {
    while let (LevelView::Succ(a), LevelView::Succ(b)) =
        (chk.st.level_view(lhs), chk.st.level_view(rhs))
    {
        lhs = a;
        rhs = b;
    }
    if let Some(tr) = trace.as_deref_mut() {
        tr.push(LevelTraceEvent::Enter { lhs, rhs });
    }
    let res = is_level_def_eq_body(chk, lhs, rhs, trace.as_deref_mut());
    if let Some(tr) = trace {
        tr.push(LevelTraceEvent::Exit {
            ok: res.as_ref().ok().copied(),
        });
    }
    res
}

fn is_level_def_eq_body<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    lhs: LevelId,
    rhs: LevelId,
    mut trace: Option<&mut Vec<LevelTraceEvent>>,
) -> R<bool> {
    if level_offset(chk, lhs) == level_offset(chk, rhs) {
        return Ok(offset(chk, lhs) == offset(chk, rhs));
    }
    let lhs2 = inst_level(chk, lhs);
    let lhs2 = normalize(chk, lhs2);
    let rhs2 = inst_level(chk, rhs);
    let rhs2 = normalize(chk, rhs2);
    if lhs != lhs2 || rhs != rhs2 {
        return is_level_def_eq_inner(chk, lhs2, rhs2, trace);
    }
    match solve(chk, lhs, rhs, trace.as_deref_mut())? {
        LB::True => return Ok(true),
        LB::False => return Ok(false),
        LB::Undef => {}
    }
    match solve(chk, rhs, lhs, trace.as_deref_mut())? {
        LB::True => return Ok(true),
        LB::False => return Ok(false),
        LB::Undef => {}
    }
    if !(has_assignable(chk, lhs) || has_assignable(chk, rhs)) {
        if chk.ctx.config().is_def_eq_stuck_ex && (is_mvar(chk, lhs) || is_mvar(chk, rhs)) {
            if let Some(tr) = trace {
                tr.push(LevelTraceEvent::Stuck { lhs, rhs });
            }
            return crate::throw_stuck();
        }
        return Ok(false);
    }
    if let Some(tr) = trace {
        tr.push(LevelTraceEvent::Stuck { lhs, rhs });
    }
    chk.ctx.mctx_mut().postpone_level(lhs, rhs);
    Ok(true)
}

/// `Level.geq u v` (src/Lean/Level.lean): a sound test that `u ≥ v` under every assignment of the
/// universe parameters, on the normalized levels.
pub(crate) fn geq<C: ArenaCtx>(chk: &mut Checker<'_, C>, u: LevelId, v: LevelId) -> bool {
    let u = normalize(chk, u);
    let v = normalize(chk, v);
    geq_go(chk, u, v)
}

fn geq_go<C: ArenaCtx>(chk: &mut Checker<'_, C>, u: LevelId, v: LevelId) -> bool {
    if u == v {
        return true;
    }
    match (chk.st.level_view(u), chk.st.level_view(v)) {
        (_, LevelView::Zero) => true,
        (_, LevelView::Max(v1, v2)) => geq_go(chk, u, v1) && geq_go(chk, u, v2),
        (LevelView::Max(u1, u2), _) => geq_go(chk, u1, v) || geq_go(chk, u2, v),
        (_, LevelView::IMax(v1, v2)) => geq_go(chk, u, v1) && geq_go(chk, u, v2),
        (LevelView::IMax(_, u2), _) => geq_go(chk, u2, v),
        (LevelView::Succ(u1), LevelView::Succ(v1)) => geq_go(chk, u1, v1),
        _ => {
            let v_base = level_offset(chk, v);
            (level_offset(chk, u) == v_base || v_base == LevelId::ZERO)
                && offset(chk, u) >= offset(chk, v)
        }
    }
}

/// `l` with every universe metavariable replaced by `0`: a lower bound of every value `l` can
/// take, since a level only grows with its arguments (`imax a 0` is `0`, the least level).
fn mvars_to_zero<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> LevelId {
    if !chk.st.level(l).has_mvar() {
        return l;
    }
    match chk.st.level_view(l) {
        LevelView::MVar(_) => LevelId::ZERO,
        LevelView::Succ(a) => {
            let a = mvars_to_zero(chk, a);
            chk.st.mk_succ(a)
        }
        LevelView::Max(a, b) => {
            let (a, b) = (mvars_to_zero(chk, a), mvars_to_zero(chk, b));
            chk.st.mk_max(a, b)
        }
        LevelView::IMax(a, b) => {
            let (a, b) = (mvars_to_zero(chk, a), mvars_to_zero(chk, b));
            chk.st.mk_imax(a, b)
        }
        _ => l,
    }
}

/// Whether the postponed constraint `l =?= r` holds under no assignment of its universe
/// metavariables: one side has none, and the other side is above it even with all of its own
/// metavariables at `0` (`max (u+1) ?v =?= u`). Lean's `isLevelDefEq` postpones such a constraint
/// while a metavariable is assignable, and only the final `processPostponed` reports it.
pub(crate) fn postponed_is_unsatisfiable<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l: LevelId,
    r: LevelId,
) -> bool {
    let l = inst_level(chk, l);
    let r = inst_level(chk, r);
    let above = |chk: &mut Checker<'_, C>, a: LevelId, b: LevelId| {
        if chk.st.level(b).has_mvar() {
            return false;
        }
        let low = mvars_to_zero(chk, a);
        let b1 = chk.st.mk_succ(b);
        geq(chk, low, b1)
    };
    above(chk, l, r) || above(chk, r, l)
}

/// Minimal `ArenaCtx` for standalone `isLevelDefEqAuxImpl` calls from `slean-lean` (universe-level
/// unification touches only `MCtx` and `Config`, never expressions or the environment).
pub struct LevelOnlyCtx {
    /// Metavariable context for the standalone level check.
    pub mctx: MCtx,
    cfg: Config,
    local_insts: Vec<(NameId, ExprId)>,
}

impl ReduceCtx for LevelOnlyCtx {
    const META_LEVELS: bool = true;
}

impl ArenaCtx for LevelOnlyCtx {
    fn mctx(&self) -> &MCtx {
        &self.mctx
    }
    fn mctx_mut(&mut self) -> &mut MCtx {
        &mut self.mctx
    }
    fn local_instances<'c>(chk: &'c mut Checker<'_, Self>) -> &'c mut Vec<(NameId, ExprId)> {
        &mut chk.ctx.local_insts
    }
    fn config(&self) -> Config {
        self.cfg
    }
    fn with_config<T>(
        chk: &mut Checker<'_, Self>,
        cfg: Config,
        f: impl FnOnce(&mut Checker<'_, Self>) -> T,
    ) -> T {
        let prev = chk.ctx.cfg;
        chk.ctx.cfg = cfg;
        let r = f(chk);
        chk.ctx.cfg = prev;
        r
    }
    fn charge_heartbeats(&self, _n: u64) {}
    fn check_heartbeats(_chk: &mut Checker<'_, Self>) -> R<()> {
        Ok(())
    }
    fn flags(&self) -> Flags {
        Flags::default()
    }
    fn is_reducible(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
    }
    fn projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<ProjInfo> {
        None
    }
    fn is_class(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
    }
    fn out_param_positions(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<Vec<u32>> {
        None
    }
    fn is_matcher(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
    }
    fn unfold_proj_inst(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<ExprId>> {
        Ok(None)
    }
    fn unification_hint_candidates(_chk: &mut Checker<'_, Self>, _t: ExprId) -> R<Vec<NameId>> {
        Ok(Vec::new())
    }
    fn is_pattern_annotation(_chk: &mut Checker<'_, Self>, _m: MDataId) -> bool {
        false
    }
    fn is_nondep_let(_chk: &mut Checker<'_, Self>, _x: ExprId) -> bool {
        false
    }
    fn let_decls_between(_chk: &mut Checker<'_, Self>, _a: ExprId, _b: ExprId) -> bool {
        false
    }
    fn structure_field_projection(
        _chk: &mut Checker<'_, Self>,
        _induct: NameId,
        _i: u32,
    ) -> Option<NameId> {
        None
    }
    fn aux_parent_projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<(u32, bool)> {
        None
    }
    fn float_of_scientific(_m: &num_bigint::BigUint, _s: bool, _e: &num_bigint::BigUint) -> f64 {
        unreachable!("no float literal here")
    }
    fn float32_of_scientific(_m: &num_bigint::BigUint, _s: bool, _e: &num_bigint::BigUint) -> f32 {
        unreachable!("no float literal here")
    }
}

/// Builds a lightweight [`Checker`] over [`LevelOnlyCtx`] for standalone `isLevelDefEqAuxImpl`, on
/// the overlay `st` (with the ids an earlier level checker interned there: `seed`, interned again
/// when `None`).
pub fn new_level_checker<'a>(
    st: slean_term::Local<'a>,
    seed: Option<crate::checker::CheckerSeed>,
    env: &'a slean_kernel::Env,
    univ_approx: bool,
    is_def_eq_stuck_ex: bool,
) -> Checker<'a, LevelOnlyCtx> {
    Checker::with_ctx_on(
        st,
        env,
        LevelOnlyCtx {
            mctx: MCtx::default(),
            local_insts: Vec::new(),
            cfg: Config {
                transparency: Transparency::Default,
                beta: true,
                iota: true,
                zeta: true,
                zeta_have: true,
                zeta_delta: false,
                zeta_unused: true,
                proj: ProjMode::Yes,
                eta_struct: 0,
                proof_irrelevance: true,
                assign_synthetic_opaque: false,
                fo_approx: false,
                ctx_approx: false,
                const_approx: false,
                quasi_pattern_approx: false,
                is_def_eq_stuck_ex,
                unification_hints: true,
                offset_cnstrs: true,
                string_lit_to_ctor: true,
                config_univ_approx: univ_approx,
                in_type_class_resolution: false,
                univ_approx,
                synth_pending_depth: 0,
                max_synth_pending_depth: 2,
            },
        },
        seed,
    )
}

/// Runs `isLevelDefEqAuxImpl lhs rhs` on `chk`, optionally recording [`LevelTraceEvent`]s when
/// `trace.Meta.isLevelDefEq*` is enabled (spec 023 FR79).
pub fn is_level_def_eq_traced<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    lhs: LevelId,
    rhs: LevelId,
    trace: Option<&mut Vec<LevelTraceEvent>>,
) -> R<bool> {
    is_level_def_eq_inner(chk, lhs, rhs, trace)
}

/// `Meta.processPostponed mayPostpone (exceptionOnFailure := false)` (Lean/Meta/Basic.lean):
/// re-checks postponed universe level constraints after a `checkpointDefEq` body returns `true`.
pub(crate) fn process_postponed<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    may_postpone: bool,
) -> R<bool> {
    if chk.ctx.mctx().num_postponed() == 0 {
        return Ok(true);
    }
    loop {
        let ps = chk.ctx.mctx_mut().take_postponed();
        let n = ps.len();
        for p in ps {
            // `withReader (fun ctx => { ctx with defEqCtx? := p.ctx? })`
            let outer = std::mem::replace(&mut chk.ctx.mctx_mut().def_eq_ctx, p.ctx);
            let r = is_level_def_eq(chk, p.lhs, p.rhs);
            chk.ctx.mctx_mut().def_eq_ctx = outer;
            if !r? {
                return Ok(false);
            }
        }
        let n2 = chk.ctx.mctx().num_postponed();
        if n2 == 0 {
            return Ok(true);
        }
        if n2 < n {
            continue;
        }
        if !may_postpone && chk.ctx.config().config_univ_approx && !chk.ctx.config().univ_approx {
            let mut cfg = chk.ctx.config();
            cfg.univ_approx = true;
            return C::with_config(chk, cfg, |chk| process_postponed(chk, may_postpone));
        }
        return Ok(may_postpone);
    }
}

/// `isListLevelDefEqAux us vs`
pub(crate) fn is_list_level_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    us: &[LevelId],
    vs: &[LevelId],
) -> R<bool> {
    if us.len() != vs.len() {
        return Ok(false);
    }
    for (&u, &v) in us.iter().zip(vs) {
        if !is_level_def_eq(chk, u, v)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `Name.cmp a b` (`Name.lt` is `cmp = lt`): anonymous first, numbers before strings, then
/// prefix-wise.
fn name_cmp<C: ArenaCtx>(chk: &Checker<'_, C>, a: NameId, b: NameId) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    match (chk.st.name_view(a), chk.st.name_view(b)) {
        (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
        (NameView::Anonymous, _) => Ordering::Less,
        (_, NameView::Anonymous) => Ordering::Greater,
        (NameView::Num(p1, i1), NameView::Num(p2, i2)) => {
            name_cmp(chk, p1, p2).then_with(|| i1.cmp(&i2))
        }
        (NameView::Num(..), NameView::Str(..)) => Ordering::Less,
        (NameView::Str(..), NameView::Num(..)) => Ordering::Greater,
        (NameView::Str(p1, s1), NameView::Str(p2, s2)) => {
            name_cmp(chk, p1, p2).then_with(|| chk.st.str(s1).cmp(chk.st.str(s2)))
        }
    }
}

/// `ctorToNat`
fn ctor_to_nat<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> u8 {
    match chk.st.level_view(l) {
        LevelView::Zero => 0,
        LevelView::Param(_) => 1,
        LevelView::MVar(_) => 2,
        LevelView::Succ(_) => 3,
        LevelView::Max(..) => 4,
        LevelView::IMax(..) => 5,
    }
}

/// `normLtAux l₁ k₁ l₂ k₂`
fn norm_lt_aux<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    l1: LevelId,
    k1: u32,
    l2: LevelId,
    k2: u32,
) -> bool {
    match (chk.st.level_view(l1), chk.st.level_view(l2)) {
        (LevelView::Succ(a), _) => norm_lt_aux(chk, a, k1 + 1, l2, k2),
        (_, LevelView::Succ(b)) => norm_lt_aux(chk, l1, k1, b, k2 + 1),
        (LevelView::Max(a1, b1), LevelView::Max(a2, b2))
        | (LevelView::IMax(a1, b1), LevelView::IMax(a2, b2)) => {
            if l1 == l2 {
                k1 < k2
            } else if a1 != a2 {
                norm_lt_aux(chk, a1, 0, a2, 0)
            } else {
                norm_lt_aux(chk, b1, 0, b2, 0)
            }
        }
        (LevelView::Param(n1), LevelView::Param(n2))
        | (LevelView::MVar(n1), LevelView::MVar(n2)) => {
            if n1 == n2 {
                k1 < k2
            } else {
                name_cmp(chk, n1, n2) == std::cmp::Ordering::Less
            }
        }
        _ => {
            if l1 == l2 {
                k1 < k2
            } else {
                ctor_to_nat(chk, l1) < ctor_to_nat(chk, l2)
            }
        }
    }
}

/// `isAlreadyNormalizedCheap`
fn already_normalized_cheap<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    match chk.st.level_view(l) {
        LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => true,
        LevelView::Succ(u) => already_normalized_cheap(chk, u),
        _ => false,
    }
}

/// `l.addOffset k`
fn add_offset<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut l: LevelId, k: u32) -> LevelId {
    for _ in 0..k {
        l = chk.st.mk_succ(l);
    }
    l
}

/// `getMaxArgsAux normalize l alreadyNormalized lvls`
fn get_max_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l: LevelId,
    normalized: bool,
    out: &mut Vec<LevelId>,
) {
    match chk.st.level_view(l) {
        LevelView::Max(a, b) => {
            get_max_args(chk, a, normalized, out);
            get_max_args(chk, b, normalized, out);
        }
        _ if !normalized => {
            let n = normalize(chk, l);
            get_max_args(chk, n, true, out);
        }
        _ => out.push(l),
    }
}

/// `accMax result prev offset`
fn acc_max<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    result: LevelId,
    prev: LevelId,
    k: u32,
) -> LevelId {
    let p = add_offset(chk, prev, k);
    if is_zero(chk, result) {
        p
    } else {
        chk.st.mk_max(result, p)
    }
}

/// `Level.normalize l` (Lean's, `src/Lean/Level.lean`: its `max` arguments sorted by `normLt`,
/// names by `Name.lt`; the kernel's normal form orders them otherwise).
pub(crate) fn normalize<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> LevelId {
    if already_normalized_cheap(chk, l) {
        return l;
    }
    let k = offset(chk, l);
    let u = level_offset(chk, l);
    match chk.st.level_view(u) {
        LevelView::Max(l1, l2) => {
            let mut lvls = Vec::new();
            get_max_args(chk, l1, false, &mut lvls);
            get_max_args(chk, l2, false, &mut lvls);
            lvls.sort_by(|&a, &b| {
                if norm_lt_aux(chk, a, 0, b, 0) {
                    std::cmp::Ordering::Less
                } else if norm_lt_aux(chk, b, 0, a, 0) {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Equal
                }
            });
            // `skipExplicit`, `isExplicitSubsumed`
            let first = lvls
                .iter()
                .position(|&x| !is_zero(chk, level_offset(chk, x)))
                .unwrap_or(lvls.len());
            let subsumed = first > 0 && {
                let max = offset(chk, lvls[first - 1]);
                lvls[first..].iter().any(|&x| offset(chk, x) >= max)
            };
            let i = if subsumed {
                first
            } else {
                first.saturating_sub(1)
            };
            // `mkMaxAux`
            let mut prev = level_offset(chk, lvls[i]);
            let mut prev_k = offset(chk, lvls[i]);
            let mut result = LevelId::ZERO;
            for j in i + 1..lvls.len() {
                let curr = level_offset(chk, lvls[j]);
                let curr_k = offset(chk, lvls[j]);
                if curr != prev {
                    result = acc_max(chk, result, prev, k + prev_k);
                }
                prev = curr;
                prev_k = curr_k;
            }
            acc_max(chk, result, prev, k + prev_k)
        }
        LevelView::IMax(l1, l2) => {
            if is_never_zero(chk, l2) {
                let m = chk.st.mk_max(l1, l2);
                let n = normalize(chk, m);
                add_offset(chk, n, k)
            } else {
                let l1 = normalize(chk, l1);
                let l2 = normalize(chk, l2);
                // `mkIMaxAux`
                let one = chk.st.mk_succ(LevelId::ZERO);
                let r = if is_zero(chk, l2) {
                    l2
                } else if is_zero(chk, l1) || l1 == one {
                    l2
                } else if l1 == l2 {
                    l1
                } else {
                    chk.st.mk_imax(l1, l2)
                };
                add_offset(chk, r, k)
            }
        }
        _ => l,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Config, Flags, LMVarDecl, MCtx, NameGen, ProjInfo, ProjMode, ReduceCtx, Transparency,
    };
    use slean_kernel::Env;
    use slean_term::{ExprId, MDataId, NameId, Store};

    struct StubCtx(MCtx, Vec<(NameId, ExprId)>);

    impl ReduceCtx for StubCtx {
        const META_LEVELS: bool = true;
    }

    impl ArenaCtx for StubCtx {
        fn mctx(&self) -> &MCtx {
            &self.0
        }
        fn mctx_mut(&mut self) -> &mut MCtx {
            &mut self.0
        }
        fn local_instances<'c>(chk: &'c mut Checker<'_, Self>) -> &'c mut Vec<(NameId, ExprId)> {
            &mut chk.ctx.1
        }
        fn config(&self) -> Config {
            Config {
                transparency: Transparency::Default,
                beta: true,
                iota: true,
                zeta: true,
                zeta_have: true,
                zeta_delta: false,
                zeta_unused: true,
                proj: ProjMode::Yes,
                eta_struct: 0,
                proof_irrelevance: true,
                assign_synthetic_opaque: false,
                fo_approx: false,
                ctx_approx: false,
                const_approx: false,
                quasi_pattern_approx: false,
                is_def_eq_stuck_ex: false,
                unification_hints: true,
                offset_cnstrs: true,
                string_lit_to_ctor: true,
                config_univ_approx: true,
                in_type_class_resolution: false,
                univ_approx: false,
                synth_pending_depth: 0,
                max_synth_pending_depth: 2,
            }
        }
        fn with_config<T>(
            chk: &mut Checker<'_, Self>,
            _cfg: Config,
            f: impl FnOnce(&mut Checker<'_, Self>) -> T,
        ) -> T {
            f(chk)
        }
        fn charge_heartbeats(&self, _n: u64) {}

        fn check_heartbeats(_chk: &mut Checker<'_, Self>) -> R<()> {
            Ok(())
        }
        fn flags(&self) -> Flags {
            Flags::default()
        }
        fn is_reducible(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<ProjInfo> {
            None
        }
        fn is_class(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn out_param_positions(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<Vec<u32>> {
            None
        }
        fn is_matcher(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn unfold_proj_inst(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<ExprId>> {
            Ok(None)
        }
        fn unification_hint_candidates(_chk: &mut Checker<'_, Self>, _t: ExprId) -> R<Vec<NameId>> {
            Ok(Vec::new())
        }
        fn is_pattern_annotation(_chk: &mut Checker<'_, Self>, _m: MDataId) -> bool {
            false
        }
        fn is_nondep_let(_chk: &mut Checker<'_, Self>, _x: ExprId) -> bool {
            false
        }
        fn let_decls_between(_chk: &mut Checker<'_, Self>, _a: ExprId, _b: ExprId) -> bool {
            false
        }
        fn structure_field_projection(
            _chk: &mut Checker<'_, Self>,
            _induct: NameId,
            _i: u32,
        ) -> Option<NameId> {
            None
        }
        fn aux_parent_projection_info(
            _chk: &mut Checker<'_, Self>,
            _c: NameId,
        ) -> Option<(u32, bool)> {
            None
        }
        fn float_of_scientific(
            _m: &num_bigint::BigUint,
            _s: bool,
            _e: &num_bigint::BigUint,
        ) -> f64 {
            unreachable!("no float literal here")
        }
        fn float32_of_scientific(
            _m: &num_bigint::BigUint,
            _s: bool,
            _e: &num_bigint::BigUint,
        ) -> f32 {
            unreachable!("no float literal here")
        }
    }

    /// spec 027 FR20: `decLevel?` (Lean/Meta/DecLevel.lean) sets `canAssignMVars := false` under
    /// `max`/`imax` so `u + 1 =?= max ?u ?v` does not force `?u := ?m1 + 1` and `?v := ?m2 + 1`,
    /// while bare `decLevel? ?u` allocates a fresh `?m` and assigns `?u := ?m + 1`.
    #[test]
    fn dec_level_does_not_assign_mvars_under_max_or_imax() {
        let base = Store::new().freeze();
        let env = Env::new();
        let mut chk = Checker::with_ctx(&base, &env, StubCtx(MCtx::default(), Vec::new()));
        let prefix = chk.st.mk_name_from_dotted("_uniq");
        let n_u = chk.st.mk_name_num(prefix, 1);
        let n_v = chk.st.mk_name_num(prefix, 2);
        let lu = chk.st.mk_level_mvar(n_u);
        let lv = chk.st.mk_level_mvar(n_v);
        let max_uv = chk.st.mk_max(lu, lv);
        let imax_uv = chk.st.mk_imax(lu, lv);
        let su = chk.st.mk_succ(lu);
        let sv = chk.st.mk_succ(lv);
        let max_su_sv = chk.st.mk_max(su, sv);
        let mut mctx = MCtx::new(
            0,
            0,
            Vec::new(),
            vec![
                LMVarDecl {
                    level: lu,
                    depth: 0,
                },
                LMVarDecl {
                    level: lv,
                    depth: 0,
                },
            ],
            [],
            [],
        );
        mctx.ngen = NameGen { prefix, idx: 10 };
        chk.ctx.0 = mctx;
        // Under max/imax, assignable mvars must not be assigned.
        assert_eq!(dec_level(&mut chk, max_uv).unwrap(), None);
        assert_eq!(dec_level(&mut chk, imax_uv).unwrap(), None);
        assert_eq!(chk.ctx.mctx().level_value(lu), None);
        assert_eq!(chk.ctx.mctx().level_value(lv), None);
        assert_eq!(chk.ctx.mctx().created_lmvars().count(), 0);
        // `max (succ ?u) (succ ?v)` still decrements cleanly to `max ?u ?v`.
        assert_eq!(dec_level(&mut chk, max_su_sv).unwrap(), Some(max_uv));
        // Top-level bare `?u` assigns `?u := succ ?fresh`.
        let fresh = dec_level(&mut chk, lu).unwrap().expect("decremented ?u");
        let expected = chk.st.mk_succ(fresh);
        assert_eq!(chk.ctx.mctx().level_value(lu), Some(expected));
        assert_eq!(chk.ctx.mctx().created_lmvars().count(), 1);
    }

    /// spec 027 FR28: a postponed universe constraint no assignment satisfies is recognized (a
    /// native elaboration that leaves one declines), and one an assignment can satisfy is not.
    #[test]
    fn a_postponed_constraint_above_its_other_side_is_unsatisfiable() {
        let base = Store::new().freeze();
        let env = Env::new();
        let mut chk = Checker::with_ctx(&base, &env, StubCtx(MCtx::default(), Vec::new()));
        let prefix = chk.st.mk_name_from_dotted("_uniq");
        let p_u = chk.st.mk_name_from_dotted("u");
        let lp = chk.st.mk_param(p_u);
        let lp1 = chk.st.mk_succ(lp);
        let n1 = chk.st.mk_name_num(prefix, 1);
        let lv = chk.st.mk_level_mvar(n1);
        let mut mctx = MCtx::new(
            0,
            0,
            Vec::new(),
            vec![LMVarDecl {
                level: lv,
                depth: 0,
            }],
            [],
            [],
        );
        mctx.ngen = NameGen { prefix, idx: 10 };
        chk.ctx.0 = mctx;
        // `max (u+1) ?v =?= u`: at least `u+1`, whatever `?v` is.
        let max_u1_v = chk.st.mk_max(lp1, lv);
        assert!(postponed_is_unsatisfiable(&mut chk, max_u1_v, lp));
        assert!(postponed_is_unsatisfiable(&mut chk, lp, max_u1_v));
        // `max u ?v =?= u` holds with `?v := 0`; `max u ?v =?= u+1` with `?v := u+1`.
        let max_u_v = chk.st.mk_max(lp, lv);
        assert!(!postponed_is_unsatisfiable(&mut chk, max_u_v, lp));
        assert!(!postponed_is_unsatisfiable(&mut chk, max_u_v, lp1));
        // `?v =?= u` holds with `?v := u`.
        assert!(!postponed_is_unsatisfiable(&mut chk, lv, lp));
    }

    /// spec 027 FR20: `checkpointDefEq` runs `processPostponed` on newly postponed level
    /// constraints: resolving them clears them from `postponed`, while a contradiction rolls back
    /// `MCtx` and leaves outer postponed constraints intact.
    #[test]
    fn checkpoint_processes_and_rolls_back_postponed_level_constraints() {
        let base = Store::new().freeze();
        let env = Env::new();
        let mut chk = Checker::with_ctx(&base, &env, StubCtx(MCtx::default(), Vec::new()));
        let prefix = chk.st.mk_name_from_dotted("_uniq");
        let p_u = chk.st.mk_name_from_dotted("u");
        let lp = chk.st.mk_param(p_u);
        let lp1 = chk.st.mk_succ(lp);
        let n1 = chk.st.mk_name_num(prefix, 1);
        let n2 = chk.st.mk_name_num(prefix, 2);
        let lu = chk.st.mk_level_mvar(n1);
        let lv = chk.st.mk_level_mvar(n2);
        let max_uv = chk.st.mk_max(lu, lv);
        let mut mctx = MCtx::new(
            0,
            0,
            Vec::new(),
            vec![
                LMVarDecl {
                    level: lu,
                    depth: 0,
                },
                LMVarDecl {
                    level: lv,
                    depth: 0,
                },
            ],
            [],
            [],
        );
        mctx.ngen = NameGen { prefix, idx: 10 };
        chk.ctx.0 = mctx;
        // Contradictory postponed constraint (`max ?u ?v =?= u` then `?u := u + 1`, `?v := 0`)
        // must fail `checkpointDefEq` and roll back both assignments and `postponed`.
        let ok = crate::defeq::check_point(&mut chk, |chk| {
            assert!(is_level_def_eq(chk, lp, max_uv)?);
            assert_eq!(chk.ctx.mctx().num_postponed(), 1);
            assert!(is_level_def_eq(chk, lu, lp1)?);
            assert!(is_level_def_eq(chk, lv, LevelId::ZERO)?);
            Ok(true)
        })
        .unwrap();
        assert!(!ok);
        assert_eq!(chk.ctx.mctx().level_value(lu), None);
        assert_eq!(chk.ctx.mctx().num_postponed(), 0);
        // Satisfied postponed constraint (`max ?u ?v =?= u` then `?u := u`, `?v := 0`) resolves
        // inside `checkpointDefEq` leaving `postponed` empty.
        let ok = crate::defeq::check_point(&mut chk, |chk| {
            assert!(is_level_def_eq(chk, lp, max_uv)?);
            assert_eq!(chk.ctx.mctx().num_postponed(), 1);
            assert!(is_level_def_eq(chk, lu, lp)?);
            assert!(is_level_def_eq(chk, lv, LevelId::ZERO)?);
            Ok(true)
        })
        .unwrap();
        assert!(ok);
        assert_eq!(chk.ctx.mctx().num_postponed(), 0);
        assert_eq!(chk.ctx.mctx().level_value(lu), Some(lp));
        assert_eq!(chk.ctx.mctx().level_value(lv), Some(LevelId::ZERO));
    }

    /// spec 023 FR79: `run_level_def_eq` records nested `Enter`/`Step`/`Stuck`/`Exit` trace events
    /// for `trace.Meta.isLevelDefEq*` replay when tracing is enabled, and solves directly via the
    /// arena `MCtx` without the old Obj `LevelDefEq` engine.
    #[test]
    fn level_def_eq_trace_records_enter_step_stuck_and_exit() {
        let store = Store::new().freeze();
        let env = Env::new();
        let mut chk = new_level_checker(store.local(), None, &env, false, false);
        let prefix = chk.st.mk_name_from_dotted("_uniq");
        let u = chk.st.mk_name_from_dotted("u");
        let v = chk.st.mk_name_from_dotted("v");
        let p = chk.st.mk_name_from_dotted("p");
        let lu = chk.st.intern_level(LevelView::MVar(u));
        let lv = chk.st.intern_level(LevelView::MVar(v));
        let lp = chk.st.intern_level(LevelView::Param(p));
        let lp1 = chk.st.mk_succ(lp);
        let max_uv = chk.st.mk_max(lu, lv);
        chk.ctx.mctx = MCtx::new(
            0,
            0,
            Vec::new(),
            vec![
                LMVarDecl {
                    level: lu,
                    depth: 0,
                },
                LMVarDecl {
                    level: lv,
                    depth: 0,
                },
            ],
            std::iter::empty(),
            std::iter::empty(),
        );
        chk.ctx.mctx.ngen = NameGen { prefix, idx: 1 };
        // 1. Postponed constraint records Enter -> Stuck -> Exit(Some(true)).
        let mut tr = Vec::new();
        let ok = is_level_def_eq_traced(&mut chk, lp, max_uv, Some(&mut tr)).unwrap();
        assert!(ok);
        assert_eq!(chk.ctx.mctx.num_postponed(), 1);
        assert!(matches!(
            tr.as_slice(),
            [
                LevelTraceEvent::Enter { .. },
                LevelTraceEvent::Stuck { .. },
                LevelTraceEvent::Exit { ok: Some(true) }
            ]
        ));
        // 2. Solving `succ p =?= ?u` records Enter -> Step -> Exit(Some(true)).
        tr.clear();
        let ok = is_level_def_eq_traced(&mut chk, lp1, lu, Some(&mut tr)).unwrap();
        assert!(ok);
        assert_eq!(chk.ctx.mctx.level_value(lu), Some(lp1));
        assert!(tr.iter().any(|e| matches!(e, LevelTraceEvent::Step { .. })));
    }
}
