//! Port of Lean v4.37.0's `src/Lean/Meta/LevelDefEq.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: universe level unification (`@[export
//! lean_is_level_def_eq]`), with postponement of the constraints it cannot solve yet.

use crate::core::rt::message::MessageData;
use crate::core::rt::trace::{
    add_trace, bool_trace_result, is_tracing_enabled_for, with_trace_node_before,
};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::{self as lean, MetaResult};
use crate::meta::infer_type::LBool;
use lean_types::lean::level::LevelMVarId;

crate::static_name! {
    C_LEVEL = "Meta.isLevelDefEq";
    C_STEP = "Meta.isLevelDefEq.step";
    C_STUCK = "Meta.isLevelDefEq.stuck";
    N_PP_INSTANTIATE_MVARS = "pp.instantiateMVars";
}

fn trace(m: &mut MetaM<'_>, cls: &Name, msg: impl FnOnce() -> MessageData) -> MetaResult<()> {
    if is_tracing_enabled_for(m.inner(), cls) {
        add_trace(m, cls, msg())?;
    }
    Ok(())
}

fn level_mvar_id(u: &Level) -> Option<&LevelMVarId> {
    match u.view() {
        LevelView::Mvar { a0 } => Some(a0),
        _ => None,
    }
}

fn is_max(u: &Level) -> bool {
    matches!(u.view(), LevelView::Max { .. })
}

fn occurs(u: &Level, v: &Level) -> bool {
    crate::data::vocab::level::occurs(u, v)
}

/// `strictOccursMax lvl v`.
fn strict_occurs_max(lvl: &Level, v: &Level) -> bool {
    match v.view() {
        LevelView::Max { a0, a1 } => {
            strict_occurs_max_visit(lvl, a0) || strict_occurs_max_visit(lvl, a1)
        }
        _ => false,
    }
}

/// `strictOccursMax.visit lvl v`.
fn strict_occurs_max_visit(lvl: &Level, v: &Level) -> bool {
    match v.view() {
        LevelView::Max { a0, a1 } => {
            strict_occurs_max_visit(lvl, a0) || strict_occurs_max_visit(lvl, a1)
        }
        _ => v != lvl && occurs(lvl, v),
    }
}

/// `mkMaxArgsDiff mvarId v acc`.
fn mk_max_args_diff(id: &LevelMVarId, v: &Level, acc: Level) -> Level {
    match v.view() {
        LevelView::Max { a0, a1 } => {
            let acc = mk_max_args_diff(id, a0, acc);
            mk_max_args_diff(id, a1, acc)
        }
        LevelView::Mvar { a0 } => {
            if a0 != id {
                crate::data::vocab::level::mk_level_max_prime(acc, v.clone())
            } else {
                acc
            }
        }
        _ => crate::data::vocab::level::mk_level_max_prime(acc, v.clone()),
    }
}

/// `solveSelfMax mvarId v`.
fn solve_self_max(m: &mut MetaM<'_>, id: &LevelMVarId, v: &Level) -> MetaResult<()> {
    let n = crate::meta::meta_basic::mk_fresh_level_mvar(m);
    let v2 = mk_max_args_diff(id, v, n);
    trace(m, C_STEP.get(), || {
        m!(
            "solveSelfMax: ",
            Level::mvar(id.clone()),
            " := ",
            v2.clone()
        )
    })?;
    lean::assign_level_mvar(m, id.clone(), v2);
    Ok(())
}

/// `tryApproxSelfMax u v`.
fn try_approx_self_max(m: &mut MetaM<'_>, u: &Level, v: &Level) -> MetaResult<bool> {
    let LevelView::Max { a0, a1 } = v.view() else {
        return Ok(false);
    };
    let (v2, id) = if let Some(id) = level_mvar_id(a1) {
        (a0, id)
    } else if let Some(id) = level_mvar_id(a0) {
        (a1, id)
    } else {
        return Ok(false);
    };
    try_approx_self_max_solve(m, u, v2, id)
}

/// `tryApproxSelfMax.solve u v' mvarId`.
fn try_approx_self_max_solve(
    m: &mut MetaM<'_>,
    u: &Level,
    v2: &Level,
    id: &LevelMVarId,
) -> MetaResult<bool> {
    if u == v2 {
        trace(m, C_STEP.get(), || {
            m!(
                "tryApproxSelfMax ",
                Level::mvar(id.clone()),
                " := ",
                u.clone()
            )
        })?;
        lean::assign_level_mvar(m, id.clone(), u.clone());
        Ok(true)
    } else {
        Ok(false)
    }
}

/// `tryApproxMaxMax u v`.
fn try_approx_max_max(m: &mut MetaM<'_>, u: &Level, v: &Level) -> MetaResult<bool> {
    let (LevelView::Max { a0: u1, a1: u2 }, LevelView::Max { a0, a1 }) = (u.view(), v.view())
    else {
        return Ok(false);
    };
    let (v2, id) = if let Some(id) = level_mvar_id(a1) {
        (a0, id)
    } else if let Some(id) = level_mvar_id(a0) {
        (a1, id)
    } else {
        return Ok(false);
    };
    try_approx_max_max_solve(m, u1, u2, v2, id)
}

/// `tryApproxMaxMax.solve u₁ u₂ v' mvarId`.
fn try_approx_max_max_solve(
    m: &mut MetaM<'_>,
    u1: &Level,
    u2: &Level,
    v2: &Level,
    id: &LevelMVarId,
) -> MetaResult<bool> {
    if u1 == v2 {
        trace(m, C_STEP.get(), || {
            m!(
                "tryApproxMaxMax ",
                Level::mvar(id.clone()),
                " := ",
                u2.clone()
            )
        })?;
        lean::assign_level_mvar(m, id.clone(), u2.clone());
        Ok(true)
    } else if u2 == v2 {
        trace(m, C_STEP.get(), || {
            m!(
                "tryApproxMaxMax ",
                Level::mvar(id.clone()),
                " := ",
                u1.clone()
            )
        })?;
        lean::assign_level_mvar(m, id.clone(), u1.clone());
        Ok(true)
    } else {
        Ok(false)
    }
}

/// `postponeIsLevelDefEq lhs rhs`.
fn postpone_is_level_def_eq(m: &mut MetaM<'_>, lhs: &Level, rhs: &Level) -> MetaResult<()> {
    use crate::core::rt::core_m::CoreOps;
    let r = m.inner().ref_();
    let ctx_q = m.context().def_eq_ctx_q().clone();
    trace(m, C_STUCK.get(), || m!(lhs.clone(), " =?= ", rhs.clone()))?;
    let entry =
        lean_types::lean::meta::basic::PostponedEntry::mk(r, lhs.clone(), rhs.clone(), ctx_q);
    m.state().update(|s| {
        use slean_rt::containers::PersistentArrayExt;
        let ps = s.postponed().clone();
        let s = s.with_postponed(slean_rt::containers::PersistentArrayExt::empty());
        s.with_postponed(ps.push(entry))
    });
    Ok(())
}

/// `isMVarWithGreaterDepth v mvarId`.
fn is_mvar_with_greater_depth(m: &mut MetaM<'_>, v: &Level, id: &LevelMVarId) -> MetaResult<bool> {
    match level_mvar_id(v) {
        Some(id2) => {
            let d2 = crate::meta::meta_basic::lmvar_id_get_level(m, id2)?;
            let d = crate::meta::meta_basic::lmvar_id_get_level(m, id)?;
            Ok(d2 > d)
        }
        None => Ok(false),
    }
}

/// `solve u v`.
fn solve(m: &mut MetaM<'_>, u: &Level, v: &Level) -> MetaResult<LBool> {
    match u.view() {
        LevelView::Mvar { a0: id } => {
            if crate::meta::meta_basic::lmvar_id_is_read_only(m, id)? {
                return Ok(LBool::Undef);
            }
            if is_mvar_with_greater_depth(m, v, id)? {
                trace(m, C_STEP.get(), || m!(v.clone(), " := ", u.clone()))?;
                lean::assign_level_mvar(
                    m,
                    level_mvar_id(v).expect("a level metavariable").clone(),
                    u.clone(),
                );
                return Ok(LBool::True);
            }
            if !occurs(u, v) {
                trace(m, C_STEP.get(), || m!(u.clone(), " := ", v.clone()))?;
                lean::assign_level_mvar(m, id.clone(), v.clone());
                return Ok(LBool::True);
            }
            if is_max(v) && !strict_occurs_max(u, v) {
                solve_self_max(m, id, v)?;
                return Ok(LBool::True);
            }
            return Ok(LBool::Undef);
        }
        _ => {}
    }
    if level_mvar_id(v).is_some() {
        return Ok(LBool::Undef);
    }
    match (u.view(), v.view()) {
        (LevelView::Zero, LevelView::Max { a0, a1 }) => Ok(
            if is_level_def_eq_aux_impl(m, Level::zero(), a0.clone())?
                && is_level_def_eq_aux_impl(m, Level::zero(), a1.clone())?
            {
                LBool::True
            } else {
                LBool::False
            },
        ),
        (LevelView::Zero, LevelView::Imax { a1, .. }) => {
            Ok(if is_level_def_eq_aux_impl(m, Level::zero(), a1.clone())? {
                LBool::True
            } else {
                LBool::False
            })
        }
        (LevelView::Zero, LevelView::Succ { .. }) => Ok(LBool::False),
        (LevelView::Succ { a0: u2 }, _) => {
            if matches!(v.view(), LevelView::Param { .. }) {
                return Ok(LBool::False);
            }
            if level_mvar_id(u2).is_some() && occurs(u2, v) {
                return Ok(LBool::Undef);
            }
            match crate::meta::dec_level::exports::dec_level_q(m, v.clone())?
                .get()
                .cloned()
            {
                Some(v2) => Ok(if is_level_def_eq_aux_impl(m, u2.clone(), v2)? {
                    LBool::True
                } else {
                    LBool::False
                }),
                None => Ok(LBool::Undef),
            }
        }
        _ => {
            if m.context().univ_approx() {
                if try_approx_self_max(m, u, v)? {
                    return Ok(LBool::True);
                }
                if try_approx_max_max(m, u, v)? {
                    return Ok(LBool::True);
                }
            }
            Ok(LBool::Undef)
        }
    }
}

/// `hasAssignableLevelMVar u`.
fn has_assignable_level_mvar(m: &MetaM<'_>, u: &Level) -> bool {
    match u.view() {
        LevelView::Succ { a0 } => a0.has_mvar() && has_assignable_level_mvar(m, a0),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            (a0.has_mvar() && has_assignable_level_mvar(m, a0))
                || (a1.has_mvar() && has_assignable_level_mvar(m, a1))
        }
        LevelView::Mvar { a0 } => m.with_mctx_ref(|mctx| {
            use slean_rt::containers::PersistentHashMapExt;
            let decl = mctx
                .l_decls()
                .find(a0)
                .expect("getLevelDecl: unknown level metavariable");
            decl.depth() >= mctx.level_assign_depth()
        }),
        _ => false,
    }
}

/// `isLevelDefEqAuxImpl lhs rhs` (`@[export lean_is_level_def_eq]`).
pub fn is_level_def_eq_aux_impl(m: &mut MetaM<'_>, lhs: Level, rhs: Level) -> MetaResult<bool> {
    let (mut lhs, mut rhs) = (lhs, rhs);
    loop {
        match (lhs.view(), rhs.view()) {
            (LevelView::Succ { a0: l }, LevelView::Succ { a0: r }) => {
                let (l, r) = (l.clone(), r.clone());
                lhs = l;
                rhs = r;
            }
            _ => break,
        }
    }
    with_trace_node_before(
        m,
        C_LEVEL.get(),
        bool_trace_result,
        |m| {
            // `withSetOptionByName `pp.instantiateMVars false do addMessageContext m!"{lhs} =?= {rhs}"`.
            let msg = m!(lhs.clone(), " =?= ", rhs.clone());
            crate::meta::synth_instance::with_options_unrestricted_meta(
                m,
                |o| {
                    crate::core::rt::imports::options_set_bool(
                        o,
                        N_PP_INSTANTIATE_MVARS.get().clone(),
                        false,
                    )
                },
                &|m| {
                    use crate::core::rt::trace::TraceM;
                    m.add_message_context(msg.clone())
                },
            )
        },
        |m| level_def_eq_body(m, &lhs, &rhs),
        true,
        "",
    )
}

fn level_def_eq_body(m: &mut MetaM<'_>, lhs: &Level, rhs: &Level) -> MetaResult<bool> {
    if crate::data::vocab::level::get_level_offset(lhs)
        == crate::data::vocab::level::get_level_offset(rhs)
    {
        return Ok(crate::data::vocab::level::get_offset(lhs)
            == crate::data::vocab::level::get_offset(rhs));
    }
    let l2 = lean::instantiate_level_mvars(m, lhs.clone());
    let r2 = lean::instantiate_level_mvars(m, rhs.clone());
    if !l2.has_mvar() && !r2.has_mvar() {
        return Ok(crate::data::vocab::level::is_equiv(&l2, &r2));
    }
    let l2 = crate::data::vocab::level::normalize(&l2);
    let r2 = crate::data::vocab::level::normalize(&r2);
    if lhs != &l2 || rhs != &r2 {
        return is_level_def_eq_aux_impl(m, l2, r2);
    }
    let r = solve(m, lhs, rhs)?;
    if r != LBool::Undef {
        return Ok(r == LBool::True);
    }
    let r = solve(m, rhs, lhs)?;
    if r != LBool::Undef {
        return Ok(r == LBool::True);
    }
    if !(has_assignable_level_mvar(m, lhs) || has_assignable_level_mvar(m, rhs)) {
        if m.config_ref().is_def_eq_stuck_ex()
            && (level_mvar_id(lhs).is_some() || level_mvar_id(rhs).is_some())
        {
            trace(m, C_STUCK.get(), || m!(lhs.clone(), " =?= ", rhs.clone()))?;
            return crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m).map(|_| false);
        }
        return Ok(false);
    }
    postpone_is_level_def_eq(m, lhs, rhs)?;
    Ok(true)
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    use lean_types::lean::data::l_bool::LBool as LeanLBool;

    #[lean_obj::lean_export("_private.Lean.Meta.LevelDefEq.0.Lean.Meta.strictOccursMax", boxed)]
    pub fn strict_occurs_max(lvl: &Level, v: &Level) -> bool {
        super::strict_occurs_max(lvl, v)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.LevelDefEq.0.Lean.Meta.strictOccursMax.visit",
        boxed
    )]
    pub fn strict_occurs_max_visit(lvl: &Level, v: &Level) -> bool {
        super::strict_occurs_max_visit(lvl, v)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.LevelDefEq.0.Lean.Meta.mkMaxArgsDiff", boxed)]
    pub fn mk_max_args_diff(id: &LevelMVarId, v: Level, acc: Level) -> Level {
        super::mk_max_args_diff(id, &v, acc)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.LevelDefEq.0.Lean.Meta.solveSelfMax", boxed)]
    pub fn solve_self_max(m: &mut MetaM<'_>, id: LevelMVarId, v: Level) -> MetaResult<()> {
        super::solve_self_max(m, &id, &v)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.LevelDefEq.0.Lean.Meta.tryApproxSelfMax", boxed)]
    pub fn try_approx_self_max(m: &mut MetaM<'_>, u: Level, v: Level) -> MetaResult<bool> {
        super::try_approx_self_max(m, &u, &v)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.LevelDefEq.0.Lean.Meta.tryApproxSelfMax.solve",
        boxed
    )]
    pub fn try_approx_self_max_solve(
        m: &mut MetaM<'_>,
        u: Level,
        v2: &Level,
        id: LevelMVarId,
    ) -> MetaResult<bool> {
        super::try_approx_self_max_solve(m, &u, v2, &id)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.LevelDefEq.0.Lean.Meta.tryApproxMaxMax", boxed)]
    pub fn try_approx_max_max(m: &mut MetaM<'_>, u: Level, v: Level) -> MetaResult<bool> {
        super::try_approx_max_max(m, &u, &v)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.LevelDefEq.0.Lean.Meta.tryApproxMaxMax.solve",
        boxed
    )]
    pub fn try_approx_max_max_solve(
        m: &mut MetaM<'_>,
        u1: Level,
        u2: Level,
        v2: &Level,
        id: LevelMVarId,
    ) -> MetaResult<bool> {
        super::try_approx_max_max_solve(m, &u1, &u2, v2, &id)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.LevelDefEq.0.Lean.Meta.postponeIsLevelDefEq",
        boxed
    )]
    pub fn postpone_is_level_def_eq(m: &mut MetaM<'_>, lhs: Level, rhs: Level) -> MetaResult<()> {
        super::postpone_is_level_def_eq(m, &lhs, &rhs)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.LevelDefEq.0.Lean.Meta.isMVarWithGreaterDepth",
        boxed
    )]
    pub fn is_mvar_with_greater_depth(
        m: &mut MetaM<'_>,
        v: Level,
        id: LevelMVarId,
    ) -> MetaResult<bool> {
        super::is_mvar_with_greater_depth(m, &v, &id)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.LevelDefEq.0.Lean.Meta.solve", boxed, ret_repr = u8)]
    pub fn solve(m: &mut MetaM<'_>, u: Level, v: Level) -> MetaResult<LeanLBool> {
        Ok(match super::solve(m, &u, &v)? {
            LBool::False => LeanLBool::False,
            LBool::True => LeanLBool::True,
            LBool::Undef => LeanLBool::Undef,
        })
    }
    use super::*;

    /// `isLevelDefEqAuxImpl lhs rhs` (`@[export lean_is_level_def_eq]`).
    #[lean_obj::lean_export(
        "Lean.Meta.isLevelDefEqAuxImpl",
        symbol = "lean_is_level_def_eq",
        boxed
    )]
    pub fn is_level_def_eq_aux_impl(m: &mut MetaM<'_>, lhs: Level, rhs: Level) -> MetaResult<bool> {
        super::is_level_def_eq_aux_impl(m, lhs, rhs)
    }
}
