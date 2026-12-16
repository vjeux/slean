//! Meta's universe level unifier (`isLevelDefEqAux`, Lean v4.36.0's `src/Lean/Meta/LevelDefEq.lean`
//! and `decLevel?` of `src/Lean/Meta/DecLevel.lean`; Copyright (c) 2019 Microsoft Corporation,
//! Apache 2.0) over the native metavariable context. What would make a fresh universe
//! metavariable (`solveSelfMax`, `decLevel?` of one) or postpone a constraint declines.

use crate::{ArenaCtx, decline, inst_level};
use slean_kernel::{Checker, R};
use slean_term::{LevelId, LevelView, Terms as _, TermsMut as _};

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
fn has_assignable<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    if !chk.st.level(l).has_mvar() {
        return false;
    }
    match chk.st.level_view(l) {
        LevelView::MVar(_) => chk.ctx.mctx().level_assignable(l),
        LevelView::Succ(a) => has_assignable(chk, a),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            has_assignable(chk, a) || has_assignable(chk, b)
        }
        _ => false,
    }
}

/// `decLevel? v`: `v` minus one, when that is a level. A metavariable would be assigned
/// `succ ?n` for a fresh `?n`: declined.
fn dec_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, v: LevelId) -> R<Option<LevelId>> {
    let v = inst_level(chk, v);
    match chk.st.level_view(v) {
        LevelView::Zero | LevelView::Param(_) => Ok(None),
        LevelView::Succ(a) => Ok(Some(a)),
        LevelView::MVar(_) => {
            if chk.ctx.mctx().level_assignable(v) {
                decline("decLevel? would assign a fresh universe metavariable")
            } else {
                Ok(None)
            }
        }
        // `decAux?`: both sides decremented (`mkLevelMax'`); `imax u v` is `max u v` once `v`
        // decrements.
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            let Some(a) = dec_level(chk, a)? else {
                return Ok(None);
            };
            let Some(b) = dec_level(chk, b)? else {
                return Ok(None);
            };
            Ok(Some(mk_level_max_prime(chk, a, b)))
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
fn is_never_zero<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    match chk.st.level_view(l) {
        LevelView::Succ(_) => true,
        LevelView::Max(a, b) => is_never_zero(chk, a) || is_never_zero(chk, b),
        LevelView::IMax(_, b) => is_never_zero(chk, b),
        _ => false,
    }
}

/// `mkLevelIMax' u v` (cheap simplifications, else `imax u v`).
pub(crate) fn mk_level_imax_prime<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    u: LevelId,
    v: LevelId,
) -> LevelId {
    if is_never_zero(chk, v) {
        mk_level_max_prime(chk, u, v)
    } else if is_zero(chk, v) || is_zero(chk, u) {
        v
    } else if u == v {
        u
    } else {
        chk.st.mk_imax(u, v)
    }
}

/// `mkLevelMax' u v` (`mkLevelMaxCore`'s cheap simplifications, else `max u v`).
pub(crate) fn mk_level_max_prime<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    u: LevelId,
    v: LevelId,
) -> LevelId {
    let subsumes = |chk: &Checker<'_, C>, u: LevelId, v: LevelId| {
        if is_explicit(chk, v) && offset(chk, u) >= offset(chk, v) {
            return true;
        }
        match chk.st.level_view(u) {
            LevelView::Max(u1, u2) => v == u1 || v == u2,
            _ => false,
        }
    };
    if u == v {
        u
    } else if is_zero(chk, u) {
        v
    } else if is_zero(chk, v) || subsumes(chk, u, v) {
        u
    } else if subsumes(chk, v, u) {
        v
    } else if level_offset(chk, u) == level_offset(chk, v) {
        if offset(chk, u) >= offset(chk, v) {
            u
        } else {
            v
        }
    } else {
        chk.st.mk_max(u, v)
    }
}

/// The `LBool` of `solve`.
enum LB {
    True,
    False,
    Undef,
}

/// `solve u v`
fn solve<C: ArenaCtx>(chk: &mut Checker<'_, C>, u: LevelId, v: LevelId) -> R<LB> {
    match (chk.st.level_view(u), chk.st.level_view(v)) {
        (LevelView::MVar(_), _) => {
            if chk.ctx.mctx().level_read_only(u) {
                return Ok(LB::Undef);
            }
            if is_mvar(chk, v) && chk.ctx.mctx().level_depth(v) > chk.ctx.mctx().level_depth(u) {
                chk.ctx.mctx_mut().assign_level(v, u);
                return Ok(LB::True);
            }
            if !occurs(chk, u, v) {
                chk.ctx.mctx_mut().assign_level(u, v);
                return Ok(LB::True);
            }
            if matches!(chk.st.level_view(v), LevelView::Max(..)) && !strict_occurs_max(chk, u, v) {
                return decline("solveSelfMax makes a fresh universe metavariable");
            }
            Ok(LB::Undef)
        }
        (_, LevelView::MVar(_)) => Ok(LB::Undef),
        (LevelView::Zero, LevelView::Max(v1, v2)) => {
            let z = chk.st.intern_level(LevelView::Zero);
            Ok(
                if is_level_def_eq(chk, z, v1)? && is_level_def_eq(chk, z, v2)? {
                    LB::True
                } else {
                    LB::False
                },
            )
        }
        (LevelView::Zero, LevelView::IMax(_, v2)) => {
            let z = chk.st.intern_level(LevelView::Zero);
            Ok(if is_level_def_eq(chk, z, v2)? {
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
            match dec_level(chk, v)? {
                Some(v) => Ok(if is_level_def_eq(chk, u1, v)? {
                    LB::True
                } else {
                    LB::False
                }),
                None => Ok(LB::Undef),
            }
        }
        _ => {
            if chk.ctx.config().univ_approx() {
                return decline("univApprox: tryApproxSelfMax/tryApproxMaxMax");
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
    if let (LevelView::Succ(a), LevelView::Succ(b)) =
        (chk.st.level_view(lhs), chk.st.level_view(rhs))
    {
        return is_level_def_eq(chk, a, b);
    }
    if level_offset(chk, lhs) == level_offset(chk, rhs) {
        return Ok(offset(chk, lhs) == offset(chk, rhs));
    }
    let lhs2 = inst_level(chk, lhs);
    let lhs2 = chk.level_normalize(lhs2);
    let rhs2 = inst_level(chk, rhs);
    let rhs2 = chk.level_normalize(rhs2);
    if lhs != lhs2 || rhs != rhs2 {
        return is_level_def_eq(chk, lhs2, rhs2);
    }
    match solve(chk, lhs, rhs)? {
        LB::True => return Ok(true),
        LB::False => return Ok(false),
        LB::Undef => {}
    }
    match solve(chk, rhs, lhs)? {
        LB::True => return Ok(true),
        LB::False => return Ok(false),
        LB::Undef => {}
    }
    if !(has_assignable(chk, lhs) || has_assignable(chk, rhs)) {
        if chk.ctx.config().is_def_eq_stuck_ex && (is_mvar(chk, lhs) || is_mvar(chk, rhs)) {
            return decline("isLevelDefEq: stuck (isDefEqStuckEx)");
        }
        return Ok(false);
    }
    decline("isLevelDefEq: postponed")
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
