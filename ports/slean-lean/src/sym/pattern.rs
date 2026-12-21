//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Pattern.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): matching and unifying patterns (`Pattern.match?`,
//! `Pattern.unify?`), and the structural definitional equality `isDefEqS` with Miller pattern
//! unification.
//!
//! The two monads of the file, `UnifyM` and `DefEqM`, are private to it and never escape a
//! port: their contexts and states are plain Rust here (PORT-DESIGN: data that never
//! escapes), patterns built from declarations and proofs (`mkPatternFrom*`). Safe code over
//! lean-types handles; its C entries are generated
//! (by its `#[lean_export]` attributes).

use crate::core::rt::views::{ExprExt, LevelExt};
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::abstract_s::mk_lambda_fvars_s;
use crate::sym::alpha_share_builder::mk_fvar_s;
use crate::sym::eta::eta_reduce;
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::instantiate_mvars_s::instantiate_mvars_s;
use crate::sym::instantiate_s::{instantiate_rev_beta_s, instantiate_rev_s};
use crate::sym::max_fvar::get_max_fvar;
use crate::sym::offset::{is_nat_value, is_offset_opt, is_offset_opt2, to_offset};
use crate::sym::sym_m::{
    is_def_eq_i, lean_panic, share, share_common, share_common_without_checks_fresh, throw_error,
};
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::assoc_list::{AssocList, AssocListView};
use lean_types::lean::data::l_option::LOptionView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::level::{Level, LevelMVarId, LevelView};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::meta::sym::offset::{Offset, OffsetView};
use lean_types::lean::meta::sym::pattern::{MatchUnifyResult, Pattern};
use lean_types::lean::meta::sym::sym_m::{ProofInstArgInfo, ProofInstInfo};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

type Res<T> = Result<T, Exception>;

name! {
    EQ = "Eq",
    HADD = "HAdd.hAdd",
}

/// The `MetaM` layer of a `SymM` handle.
fn meta<'b, 'a>(s: &'b mut SymM<'a>) -> &'b mut MetaM<'a> {
    s.inner_mut()
}

/// `isDefEqTypes α β`: `isDefEq` at implicit transparency (Lean v4.38 `Sym/Pattern.lean`).
pub fn is_def_eq_types(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Implicit,
        |m| crate::meta::imports::is_expr_def_eq(m, a, b),
    )
}

/// `argsInfo[i]!`: the info, or the out-of-bounds panic and `default` (neither a proof nor an
/// instance).
fn arg_info_bang(infos: &LArray<ProofInstArgInfo>, i: usize) -> ProofInstArgInfo {
    match infos.get(i) {
        Some(a) => a.clone(),
        None => {
            lean_panic("Error: index out of bounds");
            ProofInstArgInfo::mk(false, false)
        }
    }
}

/// `p.isInstance i`.
pub fn pattern_is_instance(p: &Pattern, i: usize) -> bool {
    match p.var_infos_q().get() {
        None => false,
        Some(vi) => arg_info_bang(vi.args_info(), i).is_instance(),
    }
}

/// `p.isProof i`.
pub fn pattern_is_proof(p: &Pattern, i: usize) -> bool {
    match p.var_infos_q().get() {
        None => false,
        Some(vi) => arg_info_bang(vi.args_info(), i).is_proof(),
    }
}

/// `uvarPrefix` (private): `_uvar`, the prefix of the pattern's universe variables.
fn uvar_prefix() -> Name {
    Name::from_obj(lean_consts::c_l_private_lean_meta_sym_pattern_0_lean_meta_sym_uvarprefix())
}

/// `isUVar n`: `n` is `_uvar.i`.
pub fn is_uvar(n: &Name) -> bool {
    match n.view() {
        NameView::Num { pre, .. } => *pre == uvar_prefix(),
        _ => false,
    }
}

/// `isUVar? n`: `i` when `n` is `_uvar.i`.
pub fn is_uvar_q(n: &Name) -> Option<usize> {
    match n.view() {
        NameView::Num { pre, i } if *pre == uvar_prefix() => {
            Some(i.to_u64().map_or(usize::MAX, |v| v as usize))
        }
        _ => None,
    }
}

// ----- Metavariable context helpers (`Lean/MetavarContext.lean`), in `MetaM`

/// `mvarId.isAssigned`.
fn mvar_is_assigned(m: &mut MetaM<'_>, id: &MVarId) -> bool {
    m.mctx().e_assignment().contains(id)
}

/// `isLevelMVarAssigned mvarId`.
fn level_mvar_is_assigned(m: &mut MetaM<'_>, id: &LevelMVarId) -> bool {
    m.mctx().l_assignment().contains(id)
}

/// `isLevelMVarAssignable mvarId`: its depth is at least the context's level-assignment depth.
fn is_level_mvar_assignable(m: &mut MetaM<'_>, id: &LevelMVarId) -> bool {
    let mctx = m.mctx();
    match mctx.l_decls().find(id) {
        Some(decl) => decl.depth() >= mctx.level_assign_depth(),
        None => {
            // `panic! s!"unknown universe metavariable {mvarId.name}"`
            lean_panic(&format!(
                "PANIC at Lean.MetavarContext.getLevelDecl Lean.MetavarContext:511:17: unknown universe metavariable {}",
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    id.name().clone(),
                    true
                )
                .as_str()
            ));
            Nat::small(0) >= *mctx.level_assign_depth()
        }
    }
}

/// `hasAssignedLevelMVar u`.
fn has_assigned_level_mvar(m: &mut MetaM<'_>, u: &Level) -> bool {
    match u.view() {
        LevelView::Succ { a0 } => a0.has_mvar() && has_assigned_level_mvar(m, a0),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            (a0.has_mvar() && has_assigned_level_mvar(m, a0))
                || (a1.has_mvar() && has_assigned_level_mvar(m, a1))
        }
        LevelView::Mvar { a0 } => level_mvar_is_assigned(m, a0),
        _ => false,
    }
}

// ----- UnifyM

/// `UnifyM.Context` and `UnifyM.State` (private): plain Rust, they never escape `main`.
/// `pushPending`, `pushLevelPending`, `pushInstPending` and `pushCheckTypePending` are the pushes
/// onto the `*_pending` fields, and `mkResult` the `MatchUnifyResult` that `main` builds from them.
struct Unify<'p> {
    pattern: &'p Pattern,
    unify: bool,
    zeta_delta: bool,
    mvar_counter_saved: Nat,
    e_assignment: Vec<Option<Expr>>,
    u_assignment: Vec<Option<Level>>,
    e_pending: Vec<(Expr, Expr)>,
    u_pending: Vec<(Level, Level)>,
    i_pending: Vec<(Expr, Expr)>,
    t_pending: Vec<usize>,
    /// `max` level constraints delayed until the end of phase 1 (see `processLevel`).
    u_delayed: Vec<(Level, Level)>,
    us: Vec<Level>,
    args: Vec<Expr>,
    /// Accumulates `MatchUnifyResult.assignedOld` (Lean v4.38 `Sym/Pattern.lean`).
    assigned_old: bool,
}

/// `size - bidx - 1` on `Nat`s.
fn rev_index(size: usize, bidx: usize) -> usize {
    size.saturating_sub(bidx).saturating_sub(1)
}

/// A de Bruijn index of a pattern variable.
fn bvar_idx(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |v| v as usize)
}

/// `assignExprIfUnassigned bidx e`.
fn assign_expr_if_unassigned(u: &mut Unify<'_>, bidx: usize, e: &Expr) {
    let i = rev_index(u.e_assignment.len(), bidx);
    match u.e_assignment.get(i) {
        Some(None) => u.e_assignment[i] = Some(e.clone()),
        Some(Some(_)) => {}
        None => {
            // `eAssignment[i]!` out of bounds: `default` (`none`), then `set!` (a no-op).
            lean_panic("Error: index out of bounds");
        }
    }
}

/// `assignExpr bidx e`: assigns pattern variable `bidx`, or postpones a different value.
fn assign_expr(u: &mut Unify<'_>, bidx: usize, e: &Expr) -> bool {
    let i = rev_index(u.e_assignment.len(), bidx);
    let cur = match u.e_assignment.get(i) {
        Some(c) => c.clone(),
        None => {
            lean_panic("Error: index out of bounds");
            None
        }
    };
    if let Some(e2) = cur {
        if !crate::sym::expr_ptr::is_same_expr(e, &e2) {
            u.e_pending.push((e2, e.clone()));
        }
        return true;
    }
    if i < u.e_assignment.len() {
        u.e_assignment[i] = Some(e.clone());
    }
    if u.pattern.check_type_mask_q().get().is_some() {
        u.t_pending.push(i);
    }
    true
}

/// `assignLevel uidx u`.
fn assign_level(s: &mut SymM<'_>, u: &mut Unify<'_>, uidx: usize, l: &Level) -> Res<bool> {
    let cur = match u.u_assignment.get(uidx) {
        Some(c) => c.clone(),
        None => {
            lean_panic("Error: index out of bounds");
            None
        }
    };
    if let Some(l2) = cur {
        return crate::meta::meta_basic::is_level_def_eq(meta(s), l.clone(), l2);
    }
    if uidx < u.u_assignment.len() {
        u.u_assignment[uidx] = Some(l.clone());
    }
    Ok(true)
}

/// `hasAssignedUVars assignment u`.
fn has_assigned_uvars(assignment: &[Option<Level>], u: &Level) -> bool {
    if !u.has_param() {
        return false;
    }
    match u.view() {
        LevelView::Succ { a0 } => has_assigned_uvars(assignment, a0),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            has_assigned_uvars(assignment, a0) || has_assigned_uvars(assignment, a1)
        }
        LevelView::Param { a0 } => match is_uvar_q(a0) {
            Some(uidx) if uidx < assignment.len() => assignment[uidx].is_some(),
            _ => false,
        },
        _ => false,
    }
}

/// `hasUnassignedUVars assignment u`: `u` has unassigned uvars.
fn has_unassigned_uvars(assignment: &[Option<Level>], u: &Level) -> bool {
    if !u.has_param() {
        return false;
    }
    match u.view() {
        LevelView::Succ { a0 } => has_unassigned_uvars(assignment, a0),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            has_unassigned_uvars(assignment, a0) || has_unassigned_uvars(assignment, a1)
        }
        LevelView::Param { a0 } => match is_uvar_q(a0) {
            Some(uidx) if uidx < assignment.len() => assignment[uidx].is_none(),
            _ => false,
        },
        _ => false,
    }
}

/// `substAssignedUVars assignment u`.
fn subst_assigned_uvars(assignment: &[Option<Level>], u: &Level) -> Level {
    match u.view() {
        LevelView::Succ { a0 } => Level::succ(subst_assigned_uvars(assignment, a0)),
        LevelView::Max { a0, a1 } => Level::max(
            subst_assigned_uvars(assignment, a0),
            subst_assigned_uvars(assignment, a1),
        ),
        LevelView::Imax { a0, a1 } => Level::imax(
            subst_assigned_uvars(assignment, a0),
            subst_assigned_uvars(assignment, a1),
        ),
        LevelView::Param { a0 } => match is_uvar_q(a0) {
            Some(uidx) if uidx < assignment.len() => match &assignment[uidx] {
                Some(v) => v.clone(),
                None => u.clone(),
            },
            _ => u.clone(),
        },
        _ => u.clone(),
    }
}

/// `substAssignedUVarsAndNormalize u`.
fn subst_assigned_uvars_and_normalize(u: &Unify<'_>, l: &Level) -> Level {
    if !has_assigned_uvars(&u.u_assignment, l) {
        return l.clone();
    }
    crate::data::vocab::level::normalize(&subst_assigned_uvars(&u.u_assignment, l))
}

/// `tryApproxSelfMax u v`: `max v ?m =?= v` (or `max ?m v`) solved by `?m := v`.
fn try_approx_self_max(s: &mut SymM<'_>, u: &mut Unify<'_>, l: &Level, v: &Level) -> Res<bool> {
    let LevelView::Max { a0, a1 } = l.view() else {
        return Ok(false);
    };
    // `.max (.param uName) v'` first, then `.max v' (.param uName)`.
    let (u_name, v2) = match (a0.view(), a1.view()) {
        (LevelView::Param { a0: n }, _) => (n.clone(), a1.clone()),
        (_, LevelView::Param { a0: n }) => (n.clone(), a0.clone()),
        _ => return Ok(false),
    };
    let Some(uidx) = is_uvar_q(&u_name) else {
        return Ok(false);
    };
    if slean_leanobj::level::level_eq(v, &v2) {
        assign_level(s, u, uidx, v)
    } else {
        Ok(false)
    }
}

/// `decLevel? u`: `u - 1`, never assigning metavariables.
fn dec_level_q(u: &Level) -> Option<Level> {
    match u.view() {
        LevelView::Zero | LevelView::Mvar { .. } | LevelView::Param { .. } => None,
        LevelView::Succ { a0 } => Some(a0.clone()),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            let a = dec_level_q(a0)?;
            let b = dec_level_q(a1)?;
            Some(crate::data::vocab::level::mk_level_max_prime(a, b))
        }
        LevelView::_Phantom(..) => unreachable!(),
    }
}

/// `hasUVar u`.
fn has_uvar(u: &Level) -> bool {
    match u.view() {
        LevelView::Succ { a0 } => has_uvar(a0),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => has_uvar(a0) || has_uvar(a1),
        LevelView::Param { a0 } => is_uvar(a0),
        _ => false,
    }
}

/// `tryPostponeMaxCnstr u v`.
fn try_postpone_max_cnstr(u: &mut Unify<'_>, l: &Level, v: &Level) -> bool {
    match l.view() {
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            if has_uvar(a0) || has_uvar(a1) {
                u.u_pending.push((l.clone(), v.clone()));
                return true;
            }
            false
        }
        _ => false,
    }
}

/// `processLevelCore u v`: solves `u =?= v`, `v` normalized. The uvars of `u` already assigned are
/// substituted first: `processLevels [_uvar.0, max _uvar.0 _uvar.1] [0, u_1]` assigns `_uvar.0`
/// before it reaches `max _uvar.0 _uvar.1`.
fn process_level_core(s: &mut SymM<'_>, u: &mut Unify<'_>, l: &Level, v: &Level) -> Res<bool> {
    let l = subst_assigned_uvars_and_normalize(u, l);
    process_level_go(s, u, &l, v)
}

/// `processLevel u v`. A `max` constraint with unassigned uvars is underdetermined
/// (`max (_uvar.0+1) (_uvar.1+1) =?= max (max (u+1) (v+1)) (w+1)` is satisfied by
/// `_uvar.0 := max u v`, but a later `Prod.{_uvar.0, _uvar.1} =?= Prod.{u, max v w}` requires
/// `_uvar.0 := u`): it is delayed until the end of phase 1 (`processDelayedLevels`).
fn process_level(s: &mut SymM<'_>, u: &mut Unify<'_>, l: &Level, v: &Level) -> Res<bool> {
    let v = crate::data::vocab::level::normalize(v);
    if matches!(l.view(), LevelView::Max { .. })
        && matches!(v.view(), LevelView::Max { .. })
        && has_unassigned_uvars(&u.u_assignment, l)
    {
        u.u_delayed.push((l.clone(), v));
        return Ok(true);
    }
    process_level_core(s, u, l, &v)
}

/// `processDelayedLevels`: solves the `max` constraints delayed by `processLevel`; one whose uvars
/// are still unassigned is postponed to phase 2 (see `processLevelCore`).
fn process_delayed_levels(s: &mut SymM<'_>, u: &mut Unify<'_>) -> Res<bool> {
    if u.u_delayed.is_empty() {
        return Ok(true);
    }
    let delayed = u.u_delayed.clone();
    for (l, v) in &delayed {
        if !process_level_core(s, u, l, v)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `processLevel.go u v`.
fn process_level_go(s: &mut SymM<'_>, u: &mut Unify<'_>, l: &Level, v: &Level) -> Res<bool> {
    let zero = Level::zero;
    match (l.view(), v.view()) {
        (LevelView::Zero, LevelView::Zero) => Ok(true),
        (LevelView::Succ { a0: l1 }, LevelView::Succ { a0: v1 }) => process_level_go(s, u, l1, v1),
        (LevelView::Zero, LevelView::Succ { .. }) => Ok(false),
        (LevelView::Succ { .. }, LevelView::Zero) => Ok(false),
        (LevelView::Zero, LevelView::Max { a0: v1, a1: v2 }) => {
            Ok(process_level_go(s, u, &zero(), v1)? && process_level_go(s, u, &zero(), v2)?)
        }
        (LevelView::Max { a0: l1, a1: l2 }, LevelView::Zero) => {
            Ok(process_level_go(s, u, l1, &zero())? && process_level_go(s, u, l2, &zero())?)
        }
        (LevelView::Zero, LevelView::Imax { a1: v2, .. }) => process_level_go(s, u, &zero(), v2),
        (LevelView::Imax { a1: l2, .. }, LevelView::Zero) => process_level_go(s, u, l2, &zero()),
        (LevelView::Max { a0: l1, a1: l2 }, LevelView::Max { a0: v1, a1: v2 }) => {
            // Decomposing guesses the values of unassigned uvars: the constraint is postponed until
            // the types of the pattern variables have been checked at `mkPreResult`, which may
            // assign them.
            if try_postpone_max_cnstr(u, l, v) {
                return Ok(true);
            }
            if slean_leanobj::level::level_eq(l2, v1) {
                process_level_go(s, u, l1, v2)
            } else if slean_leanobj::level::level_eq(l1, v2) {
                process_level_go(s, u, l2, v1)
            } else {
                Ok(process_level_go(s, u, l1, v1)? && process_level_go(s, u, l2, v2)?)
            }
        }
        (LevelView::Imax { a0: l1, a1: l2 }, LevelView::Imax { a0: v1, a1: v2 }) => {
            Ok(process_level_go(s, u, l1, v1)? && process_level_go(s, u, l2, v2)?)
        }
        (LevelView::Param { a0: u_name }, _) => {
            if let Some(uidx) = is_uvar_q(u_name) {
                assign_level(s, u, uidx, v)
            } else if slean_leanobj::level::level_eq(l, v) {
                Ok(true)
            } else if matches!(v.view(), LevelView::Mvar { .. }) && u.unify {
                u.u_pending.push((l.clone(), v.clone()));
                Ok(true)
            } else {
                Ok(false)
            }
        }
        (LevelView::Mvar { .. }, _) | (_, LevelView::Mvar { .. }) => {
            if u.unify {
                u.u_pending.push((l.clone(), v.clone()));
                Ok(true)
            } else {
                Ok(false)
            }
        }
        _ => {
            if try_approx_self_max(s, u, l, v)? {
                return Ok(true);
            }
            if let LevelView::Succ { a0: l1 } = l.view()
                && let Some(v1) = dec_level_q(v)
            {
                return process_level_go(s, u, l1, &v1);
            }
            if let LevelView::Succ { a0: v1 } = v.view()
                && let Some(l1) = dec_level_q(l)
            {
                return process_level_go(s, u, &l1, v1);
            }
            if try_postpone_max_cnstr(u, l, v) {
                return Ok(true);
            }
            Ok(false)
        }
    }
}

/// `processLevels us vs`.
fn process_levels(
    s: &mut SymM<'_>,
    u: &mut Unify<'_>,
    us: &lean_types::List<Level>,
    vs: &lean_types::List<Level>,
) -> Res<bool> {
    let mut us = us.iter();
    let mut vs = vs.iter();
    loop {
        match (us.next(), vs.next()) {
            (None, None) => return Ok(true),
            (None, Some(_)) | (Some(_), None) => return Ok(false),
            (Some(a), Some(b)) => {
                if !process_level(s, u, a, b)? {
                    return Ok(false);
                }
            }
        }
    }
}

/// `isAssignedMVar e`: `e` is an assigned metavariable.
fn is_assigned_mvar(s: &mut SymM<'_>, e: &Expr) -> bool {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_is_assigned(meta(s), mvar_id),
        _ => false,
    }
}

/// `isQuasiOffsetCnstr p e`: `p` is `t + k` with pattern variables in `k`, and `e` a numeral or
/// an offset.
fn is_quasi_offset_cnstr(p: &Expr, e: &Expr) -> bool {
    let (f, args) = spine(p);
    match app_of(&f, &args, HADD.get(), 6) {
        Some([_, _, _, _, _, k]) => {
            crate::data::vocab::expr::has_loose_bvars(k)
                && (is_nat_value(e).is_some() || is_offset_opt(e).is_some())
        }
        _ => false,
    }
}

/// `instantiateLetsS e`: the `let` telescope `e` zeta-reduced in one pass
/// (`let x₁ := v₁; …; let xₙ := vₙ; b` becomes `b[v₁, …, vₙ]`), `e` maximally shared and the
/// result too.
fn instantiate_lets_s(s: &mut SymM<'_>, e: &Expr) -> Res<Expr> {
    let mut subst: Vec<Expr> = Vec::new();
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::LetE { value, body, .. } => {
                let v = instantiate_rev_beta_s(s, value, &LArray::from_vec(subst.clone()))?;
                subst.push(v);
                body.clone()
            }
            _ => return instantiate_rev_beta_s(s, &e, &LArray::from_vec(subst)),
        };
        e = next;
    }
}

/// `instantiateLets e`: like `instantiateLetsS`, but `e` need not be maximally shared; the result
/// is when `e` is.
fn instantiate_lets(s: &mut SymM<'_>, e: &Expr) -> Res<Expr> {
    if crate::sym::sym_m::is_max_shared(s, e) {
        return instantiate_lets_s(s, e);
    }
    let mut subst: Vec<Expr> = Vec::new();
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::LetE { value, body, .. } => {
                let args = LArray::from_vec(subst.clone());
                let v = crate::meta::infer_type::instantiate_beta_rev_range(
                    value,
                    0,
                    subst.len(),
                    &args,
                );
                subst.push(v);
                body.clone()
            }
            _ => {
                let args = LArray::from_vec(subst.clone());
                return Ok(crate::meta::infer_type::instantiate_beta_rev_range(
                    &e,
                    0,
                    subst.len(),
                    &args,
                ));
            }
        };
        e = next;
    }
}

/// `process p e`: phase 1, structural matching of the pattern subterm `p` against `e`.
fn process(s: &mut SymM<'_>, u: &mut Unify<'_>, p: &Expr, e: &Expr) -> Res<bool> {
    if crate::sym::expr_ptr::is_same_expr(p, e) {
        return Ok(true);
    }
    let e2 = consume_m_data(&eta_reduce(e));
    if !crate::sym::expr_ptr::is_same_expr(e, &e2) {
        return process(s, u, p, &e2);
    }
    match p.view() {
        ExprView::Bvar { de_bruijn_index } => Ok(assign_expr(u, bvar_idx(de_bruijn_index), e)),
        ExprView::Mdata { expr: p2, .. } => process(s, u, p2, e),
        ExprView::Const { decl_name, us } => Ok(process_const(s, u, decl_name, us, e)?
            || check_let(s, u, p, e)?
            || check_let_var(s, u, p, e)?
            || check_mvar(s, u, p, e)?),
        ExprView::Sort { u: l } => Ok(process_sort(s, u, l, e)?
            || check_let(s, u, p, e)?
            || check_let_var(s, u, p, e)?
            || check_mvar(s, u, p, e)?),
        ExprView::App { .. } => Ok(process_app(s, u, p, e)? || check_mvar(s, u, p, e)?),
        ExprView::ForallE { .. } | ExprView::Lam { .. } | ExprView::Fvar { .. } => {
            u.e_pending.push((p.clone(), e.clone()));
            Ok(true)
        }
        ExprView::Proj { .. } => {
            let msg = crate::m!(
                "unexpected kernel projection term during unification/matching",
                crate::core::rt::message::indent_expr(e),
                "\npre-process and fold them as projection applications"
            );
            throw_error(s, msg)
        }
        ExprView::Mvar { .. } | ExprView::Lit { .. } => Ok(slean_leanobj::expr_eq::expr_eqv(p, e)
            || check_let(s, u, p, e)?
            || check_let_var(s, u, p, e)?
            || check_mvar(s, u, p, e)?),
        ExprView::LetE { .. } => crate::sym::sym_m::panic_default(
            s,
            "PANIC at _private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.process Lean.Meta.Sym.Pattern:629:16: unreachable code has been reached",
        ),
        ExprView::_Phantom(..) => unreachable!(),
    }
}

/// `process.checkMVar p e`.
fn check_mvar(s: &mut SymM<'_>, u: &mut Unify<'_>, p: &Expr, e: &Expr) -> Res<bool> {
    if is_assigned_mvar(s, e) {
        let e2 = instantiate_mvars_s(s, e.clone())?;
        process(s, u, p, &e2)
    } else if u.unify && e.get_app_fn().is_mvar() {
        u.e_pending.push((p.clone(), e.clone()));
        Ok(true)
    } else {
        Ok(false)
    }
}

/// `decl.index`.
fn decl_index(decl: &LocalDecl) -> Nat {
    match decl.view() {
        LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => index.clone(),
        LocalDeclView::_Phantom(..) => unreachable!(),
    }
}

/// `decl.isLet` (`allowNondep := false`).
fn decl_is_let(decl: &LocalDecl) -> bool {
    matches!(decl.view(), LocalDeclView::Ldecl { nondep: false, .. })
}

/// `process.checkLet p e`: `e` a `let` telescope, zeta-reduced and matched.
fn check_let(s: &mut SymM<'_>, u: &mut Unify<'_>, p: &Expr, e: &Expr) -> Res<bool> {
    let e = consume_m_data(e);
    if !matches!(e.view(), ExprView::LetE { .. }) {
        return Ok(false);
    }
    let e2 = instantiate_lets_s(s, &e)?;
    process(s, u, p, &e2)
}

/// `process.checkLetVar p e`.
fn check_let_var(s: &mut SymM<'_>, u: &mut Unify<'_>, p: &Expr, e: &Expr) -> Res<bool> {
    if !u.zeta_delta {
        return Ok(false);
    }
    let ExprView::Fvar { fvar_id } = e.view() else {
        return Ok(false);
    };
    let Some(value) = crate::sym::sym_m::get_let_value_s_q(s, fvar_id)? else {
        return Ok(false);
    };
    process(s, u, p, &value)
}

/// An offset's parts: `.num k` or `.add e k`.
fn offset_parts(o: &Offset) -> (Option<Expr>, Nat) {
    match o.view() {
        OffsetView::Num { k } => (None, k.clone()),
        OffsetView::Add { e, k } => (Some(e.clone()), k.clone()),
        OffsetView::_Phantom(..) => unreachable!(),
    }
}

/// `process.processOffset p e`.
fn process_offset(s: &mut SymM<'_>, u: &mut Unify<'_>, p: &Offset, e: &Offset) -> Res<bool> {
    match (offset_parts(p), offset_parts(e)) {
        ((None, _), (None, _)) => crate::sym::sym_m::panic_default(
            s,
            "PANIC at _private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.process.processOffset Lean.Meta.Sym.Pattern:629:16: unreachable code has been reached",
        ),
        ((None, k1), (Some(e), k2)) => {
            if k1 < k2 {
                return Ok(false);
            }
            process(s, u, &crate::data::vocab::expr::mk_nat_lit(k1.sub(&k2)), &e)
        }
        ((Some(p), k1), (None, k2)) => {
            if k2 < k1 {
                return Ok(false);
            }
            let lit = share(s, crate::data::vocab::expr::mk_nat_lit(k2.sub(&k1)))?;
            process(s, u, &p, &lit)
        }
        ((Some(p), k1), (Some(e), k2)) => {
            if k1 == k2 {
                process(s, u, &p, &e)
            } else if k1 < k2 {
                if k1.is_zero() {
                    return Ok(false);
                }
                let t = share(
                    s,
                    crate::data::vocab::expr3::mk_nat_add(
                        e,
                        crate::data::vocab::expr::mk_nat_lit(k2.sub(&k1)),
                    ),
                )?;
                process(s, u, &p, &t)
            } else {
                if k2.is_zero() {
                    return Ok(false);
                }
                process(
                    s,
                    u,
                    &crate::data::vocab::expr3::mk_nat_add(
                        p,
                        crate::data::vocab::expr::mk_nat_lit(k1.sub(&k2)),
                    ),
                    &e,
                )
            }
        }
    }
}

/// `fnInfos.find? declName`.
fn assoc_find(l: &AssocList<Name, ProofInstInfo>, k: &Name) -> Option<ProofInstInfo> {
    let mut cur = l.clone();
    loop {
        let next = match cur.view() {
            AssocListView::Nil => return None,
            AssocListView::Cons { key, value, tail } => {
                if key == k {
                    return Some(value.clone());
                }
                tail.clone()
            }
            AssocListView::_Phantom(..) => unreachable!(),
        };
        cur = next;
    }
}

/// `process.processConstApp declName p e`.
fn process_const_app(
    s: &mut SymM<'_>,
    u: &mut Unify<'_>,
    decl_name: &Name,
    p: &Expr,
    e: &Expr,
) -> Res<bool> {
    let Some(info) = assoc_find(u.pattern.fn_infos(), decl_name) else {
        return process_app_default(s, u, p, e);
    };
    let num_args = p.get_app_num_args();
    process_app_with_info(s, u, p, e, num_args.saturating_sub(1), &info)
}

/// `withIncRecDepth x` in `SymM`.
pub(crate) fn with_inc_rec_depth_sym<R>(
    s: &mut SymM<'_>,
    x: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = s.inner().inner().ctx();
    let curr = ctx.curr_rec_depth().clone();
    let max = ctx.to_cold().max_rec_depth();
    if !max.is_zero() && curr == *max {
        return Err(crate::core::rt::core_m::max_rec_depth_error(
            ctx.r#ref().clone(),
        ));
    }
    let deeper = ctx.clone().with_curr_rec_depth(curr.add(&Nat::small(1)));
    let mut s2 = s.map_inner(|m| m.map_inner(|c| c.rebind(&deeper)));
    x(&mut s2)
}

/// `process.processApp p e`.
fn process_app(s: &mut SymM<'_>, u: &mut Unify<'_>, p: &Expr, e: &Expr) -> Res<bool> {
    with_inc_rec_depth_sym(s, |s| {
        let f = p.get_app_fn().clone();
        let ExprView::Const { decl_name, .. } = f.view() else {
            return process_app_default(s, u, p, e);
        };
        if process_const_app(s, u, decl_name, p, e)? {
            Ok(true)
        } else if let Some(p2) = is_offset_opt2(decl_name, p) {
            process_offset(s, u, &p2, &to_offset(e))
        } else if is_quasi_offset_cnstr(p, e) {
            u.e_pending.push((p.clone(), e.clone()));
            Ok(true)
        } else if let Some(e2) = is_offset_opt(e) {
            process_offset(s, u, &to_offset(p), &e2)
        } else {
            Ok(false)
        }
    })
}

/// `process.processAppWithInfo p e i info`.
fn process_app_with_info(
    s: &mut SymM<'_>,
    u: &mut Unify<'_>,
    p: &Expr,
    e: &Expr,
    i: usize,
    info: &ProofInstInfo,
) -> Res<bool> {
    let ExprView::App { r#fn: fp, arg: ap } = p.view() else {
        return if is_app(e) {
            Ok(false)
        } else {
            process(s, u, p, e)
        };
    };
    let e2 = consume_m_data(e);
    let ExprView::App { r#fn: fe, arg: ae } = e2.view() else {
        return Ok(check_let(s, u, p, e)? || check_let_var(s, u, p, e)?);
    };
    if !process_app_with_info(s, u, fp, fe, i.saturating_sub(1), info)? {
        return Ok(false);
    }
    match info.args_info().get(i) {
        Some(arg_info) => {
            if arg_info.is_instance() {
                if let ExprView::Bvar { de_bruijn_index } = ap.view() {
                    assign_expr_if_unassigned(u, bvar_idx(de_bruijn_index), ae);
                } else {
                    u.i_pending.push((ap.clone(), ae.clone()));
                }
                Ok(true)
            } else if arg_info.is_proof() {
                if let ExprView::Bvar { de_bruijn_index } = ap.view() {
                    assign_expr_if_unassigned(u, bvar_idx(de_bruijn_index), ae);
                }
                Ok(true)
            } else {
                process(s, u, ap, ae)
            }
        }
        None => process(s, u, ap, ae),
    }
}

/// `process.processAppDefault p e`.
fn process_app_default(s: &mut SymM<'_>, u: &mut Unify<'_>, p: &Expr, e: &Expr) -> Res<bool> {
    let ExprView::App { r#fn: fp, arg: ap } = p.view() else {
        return if is_app(e) {
            Ok(false)
        } else {
            process(s, u, p, e)
        };
    };
    let e2 = consume_m_data(e);
    let ExprView::App { r#fn: fe, arg: ae } = e2.view() else {
        return Ok(check_let(s, u, p, e)? || check_let_var(s, u, p, e)?);
    };
    if !process_app_default(s, u, fp, fe)? {
        return Ok(false);
    }
    process(s, u, ap, ae)
}

/// `process.processConst declName us e`.
fn process_const(
    s: &mut SymM<'_>,
    u: &mut Unify<'_>,
    decl_name: &Name,
    us: &lean_types::List<Level>,
    e: &Expr,
) -> Res<bool> {
    let ExprView::Const {
        decl_name: decl_name2,
        us: us2,
    } = e.view()
    else {
        return Ok(false);
    };
    if decl_name != decl_name2 {
        return Ok(false);
    }
    process_levels(s, u, us, us2)
}

/// `process.processSort u e`.
fn process_sort(s: &mut SymM<'_>, u: &mut Unify<'_>, l: &Level, e: &Expr) -> Res<bool> {
    let ExprView::Sort { u: v } = e.view() else {
        return Ok(false);
    };
    process_level(s, u, l, v)
}

// ----- Structural level definitional equality (`MetaM`)

/// `tryAssignLevelMVar u v`: assigns `u := v` when `u` is an assignable, unassigned level
/// metavariable that does not occur in `v`.
fn try_assign_level_mvar(m: &mut MetaM<'_>, u: &Level, v: &Level) -> bool {
    let LevelView::Mvar { a0: id } = u.view() else {
        return false;
    };
    if !is_level_mvar_assignable(m, id) {
        return false;
    }
    if level_mvar_is_assigned(m, id) {
        return false;
    }
    if v.has_mvar() && crate::data::vocab::level::occurs(u, v) {
        return false;
    }
    crate::meta::imports::assign_level_mvar(m, id.clone(), v.clone());
    true
}

/// `substAssignedMVarsAndNormalize u`.
fn subst_assigned_mvars_and_normalize(m: &mut MetaM<'_>, u: &Level) -> Level {
    if !has_assigned_level_mvar(m, u) {
        return crate::data::vocab::level::normalize(u);
    }
    let u = crate::meta::imports::instantiate_level_mvars(m, u.clone());
    crate::data::vocab::level::normalize(&u)
}

/// `isLevelDefEqS u v`: structural definitional equality of universe levels.
pub fn is_level_def_eq_s(m: &mut MetaM<'_>, u: &Level, v: &Level) -> Res<bool> {
    let try_normalize_first = |m: &mut MetaM<'_>, k: &dyn Fn(&mut MetaM<'_>) -> Res<bool>| {
        let u2 = subst_assigned_mvars_and_normalize(m, u);
        let v2 = subst_assigned_mvars_and_normalize(m, v);
        if !slean_leanobj::level::level_eq(&u2, u) || !slean_leanobj::level::level_eq(&v2, v) {
            is_level_def_eq_s(m, &u2, &v2)
        } else {
            k(m)
        }
    };
    let zero = Level::zero;
    if slean_leanobj::level::level_eq(u, v) {
        return Ok(true);
    }
    match (u.view(), v.view()) {
        (LevelView::Param { .. }, LevelView::Param { .. }) => Ok(false),
        (LevelView::Zero, LevelView::Zero) => unreachable!("equal levels returned above"),
        (LevelView::Succ { a0: a }, LevelView::Succ { a0: b }) => is_level_def_eq_s(m, a, b),
        (LevelView::Zero, LevelView::Succ { .. }) | (LevelView::Succ { .. }, LevelView::Zero) => {
            Ok(false)
        }
        (LevelView::Zero, LevelView::Max { a0: v1, a1: v2 }) => {
            Ok(is_level_def_eq_s(m, &zero(), v1)? && is_level_def_eq_s(m, &zero(), v2)?)
        }
        (LevelView::Max { a0: u1, a1: u2 }, LevelView::Zero) => {
            Ok(is_level_def_eq_s(m, u1, &zero())? && is_level_def_eq_s(m, u2, &zero())?)
        }
        (LevelView::Zero, LevelView::Imax { a1: v2, .. }) => is_level_def_eq_s(m, &zero(), v2),
        (LevelView::Imax { a1: u2, .. }, LevelView::Zero) => is_level_def_eq_s(m, u2, &zero()),
        (LevelView::Max { a0: u1, a1: u2 }, LevelView::Max { a0: v1, a1: v2 }) => {
            if slean_leanobj::level::level_eq(u2, v1) {
                is_level_def_eq_s(m, u1, v2)
            } else if slean_leanobj::level::level_eq(u1, v2) {
                is_level_def_eq_s(m, u2, v1)
            } else {
                let (u1, u2, v1, v2) = (u1.clone(), u2.clone(), v1.clone(), v2.clone());
                try_normalize_first(m, &|m| {
                    Ok(is_level_def_eq_s(m, &u1, &v1)? && is_level_def_eq_s(m, &u2, &v2)?)
                })
            }
        }
        (LevelView::Imax { a0: u1, a1: u2 }, LevelView::Imax { a0: v1, a1: v2 }) => {
            Ok(is_level_def_eq_s(m, u1, v1)? && is_level_def_eq_s(m, u2, v2)?)
        }
        _ => {
            if try_assign_level_mvar(m, u, v) || try_assign_level_mvar(m, v, u) {
                Ok(true)
            } else {
                // `?u+1 =?= max (a+1) (b+1)` arises from `max` constraints postponed by
                // `processLevelCore`.
                try_normalize_first(m, &|m| {
                    if let LevelView::Succ { a0: u1 } = u.view()
                        && let Some(v1) = dec_level_q(v)
                    {
                        return is_level_def_eq_s(m, u1, &v1);
                    }
                    if let LevelView::Succ { a0: v1 } = v.view()
                        && let Some(u1) = dec_level_q(u)
                    {
                        return is_level_def_eq_s(m, &u1, v1);
                    }
                    Ok(false)
                })
            }
        }
    }
}

/// `isLevelDefEqListS us vs`.
pub fn is_level_def_eq_list_s(
    m: &mut MetaM<'_>,
    us: &lean_types::List<Level>,
    vs: &lean_types::List<Level>,
) -> Res<bool> {
    let mut us = us.iter();
    let mut vs = vs.iter();
    loop {
        match (us.next(), vs.next()) {
            (None, None) => return Ok(true),
            (None, Some(_)) | (Some(_), None) => return Ok(false),
            (Some(a), Some(b)) => {
                if !is_level_def_eq_s(m, a, b)? {
                    return Ok(false);
                }
            }
        }
    }
}

// ----- DefEqM

/// `DefEqM.Context` and `DefEqM.State.assignedOld` (Lean v4.38 `Sym/Pattern.lean`).
struct DefEq {
    unify: bool,
    zeta_delta: bool,
    lctx_initial_next_index: Nat,
    mvars_new: Vec<MVarId>,
    mvars_to_check_type: Vec<MVarId>,
    mvar_counter_saved: Nat,
    assigned_old: std::cell::Cell<bool>,
}

fn def_eq_assign(s: &mut SymM<'_>, d: &DefEq, mvar_id: &MVarId, value: Expr) -> Res<()> {
    if !d.assigned_old.get() {
        let decl = crate::meta::imports::mvar_id_get_decl(meta(s), mvar_id.clone())?;
        if *decl.index() < d.mvar_counter_saved {
            d.assigned_old.set(true);
        }
    }
    crate::meta::imports::mvar_id_assign(meta(s), mvar_id.clone(), value)
}

/// `isDefEqBindingS a b`: both binder telescopes opened at once, then their domains and bodies.
fn is_def_eq_binding_s(s: &mut SymM<'_>, d: &DefEq, a: &Expr, b: &Expr) -> Res<bool> {
    let m = meta(s);
    let lctx = m.lctx().clone();
    let local_insts = m.local_instances().clone();
    binding_go(
        s,
        d,
        lctx,
        local_insts,
        Vec::new(),
        a.clone(),
        b.clone(),
        Vec::new(),
    )
}

/// `isDefEqBindingS.go lctx localInsts fvars e₁ e₂ ds₂`.
#[allow(clippy::too_many_arguments)]
fn binding_go(
    s: &mut SymM<'_>,
    d: &DefEq,
    lctx: lean_types::lean::local_context::LocalContext,
    local_insts: LArray<lean_types::lean::metavar_context::LocalInstance>,
    mut fvars: Vec<Expr>,
    e1: Expr,
    e2: Expr,
    mut ds2: Vec<Expr>,
) -> Res<bool> {
    let parts = |e: &Expr| match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } => Some((1u8, binder_name.clone(), binder_type.clone(), body.clone())),
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            ..
        } => Some((2u8, binder_name.clone(), binder_type.clone(), body.clone())),
        _ => None,
    };
    match (parts(&e1), parts(&e2)) {
        (Some((k1, n, d1, b1)), Some((k2, _, d2, b2))) if k1 == k2 => {
            let subst = LArray::from_vec(fvars.clone());
            let d1 = instantiate_rev_s(s, &d1, &subst)?;
            let d2 = instantiate_rev_s(s, &d2, &subst)?;
            let fvar_id = meta(s).mk_fresh_fvar_id();
            let fvar = mk_fvar_s(s, fvar_id.clone())?;
            let lctx = crate::data::vocab::local_context::mk_local_decl(
                lctx,
                fvar_id,
                n,
                d1.clone(),
                lean_types::lean::expr::BinderInfo::from_repr(0),
                lean_types::lean::local_context::LocalDeclKind::from_repr(0),
            );
            // v4.37's `isClass?` is monadic (spec 036 FR4).
            let local_insts = match crate::sym::is_class::is_class_m(meta(s), &d1)?.get() {
                Some(class_name) => {
                    local_insts.push(lean_types::lean::metavar_context::LocalInstance::mk(
                        class_name.clone(),
                        fvar.clone(),
                    ))
                }
                None => local_insts,
            };
            fvars.push(fvar);
            ds2.push(d2);
            binding_go(s, d, lctx, local_insts, fvars, b1, b2, ds2)
        }
        _ => {
            // `withLCtx lctx localInsts`.
            let ctx = meta(s)
                .ctx()
                .clone()
                .with_lctx(lctx)
                .with_local_instances(local_insts);
            let mut s2 = s.map_inner(|m| m.rebind(&ctx));
            let s = &mut s2;
            // `checkDomains fvars ds₂`.
            for (fvar, d2) in fvars.iter().zip(ds2.iter()) {
                let id = crate::sym::sym_m::fvar_id_bang(fvar);
                let decl = crate::meta::imports::fvar_id_get_decl(meta(s), id)?;
                let fvar_type = crate::meta::basic::LocalDeclExt::type_(&decl).clone();
                if !is_def_eq_main(s, d, &fvar_type, d2)? {
                    return Ok(false);
                }
            }
            let subst = LArray::from_vec(fvars);
            let t1 = instantiate_rev_s(s, &e1, &subst)?;
            let t2 = instantiate_rev_s(s, &e2, &subst)?;
            is_def_eq_main(s, d, &t1, &t2)
        }
    }
}

/// `isAssignableMVar mvarId`.
fn is_assignable_mvar(s: &mut SymM<'_>, d: &DefEq, id: &MVarId) -> Res<bool> {
    if d.unify {
        let ro = crate::meta::meta_basic::exports::mvar_id_is_read_only_or_synthetic_opaque(
            meta(s),
            id.clone(),
        )?;
        Ok(!ro)
    } else {
        Ok(d.mvars_new.iter().any(|m| m == id))
    }
}

/// `isMillerPatternArgs e`: the arguments of `e` are pairwise distinct free variables
/// introduced by this `isDefEqS` call.
fn is_miller_pattern_args(s: &mut SymM<'_>, d: &DefEq, e: &Expr) -> bool {
    // `isUniqueArgUpTo curr e' fvarId`.
    fn is_unique_arg_up_to(curr: &Expr, e2: &Expr, fvar_id: &FVarId) -> bool {
        let mut curr = curr.clone();
        loop {
            if crate::sym::expr_ptr::is_same_expr(&curr, e2) {
                return true;
            }
            let next = match curr.view() {
                ExprView::App { r#fn: f, arg } => match arg.view() {
                    ExprView::Fvar { fvar_id: id2 } => {
                        if fvar_id == id2 {
                            return false;
                        }
                        f.clone()
                    }
                    _ => return false,
                },
                _ => return false,
            };
            curr = next;
        }
    }
    let initial = d.lctx_initial_next_index.clone();
    let lctx = meta(s).lctx().clone();
    let mut cur = e.clone();
    loop {
        let next = match cur.view() {
            ExprView::App { r#fn: f, arg } => match arg.view() {
                ExprView::Fvar { fvar_id } => {
                    match lctx.fvar_id_to_decl().find(fvar_id) {
                        Some(decl) => {
                            if !(decl_index(decl) >= initial
                                && is_unique_arg_up_to(e, &cur, fvar_id))
                            {
                                return false;
                            }
                        }
                        None => return false,
                    }
                    f.clone()
                }
                _ => return false,
            },
            _ => return true,
        };
        cur = next;
    }
}

/// `mayAssign t s`: the maximal free variable of `s` is no later than `t`'s.
fn may_assign(s: &mut SymM<'_>, t: &Expr, v: &Expr) -> Res<bool> {
    let Some(s_max) = get_max_fvar(v, s)?.get().cloned() else {
        return Ok(true);
    };
    let Some(t_max) = get_max_fvar(t, s)?.get().cloned() else {
        return Ok(false);
    };
    let s_decl = crate::meta::imports::fvar_id_get_decl(meta(s), s_max)?;
    let t_decl = crate::meta::imports::fvar_id_get_decl(meta(s), t_max)?;
    Ok(decl_index(&t_decl) >= decl_index(&s_decl))
}

/// `LBool`.
#[derive(Clone, Copy, PartialEq)]
enum LBool {
    True,
    False,
    Undef,
}

/// `tryAssignMillerPattern tFn t s`: `?m a₁ … aₙ =?= s` solved by `?m := fun x₁ … xₙ => s`.
fn try_assign_miller_pattern(
    s: &mut SymM<'_>,
    d: &DefEq,
    t_fn: &Expr,
    t: &Expr,
    v: &Expr,
) -> Res<LBool> {
    let ExprView::Mvar { mvar_id } = t_fn.view() else {
        return Ok(LBool::Undef);
    };
    if !is_assignable_mvar(s, d, mvar_id)? {
        return Ok(LBool::Undef);
    }
    if !is_miller_pattern_args(s, d, t) {
        return Ok(LBool::Undef);
    }
    let v = if is_app(t) {
        let args = LArray::from_vec(t.get_app_args().to_vec());
        mk_lambda_fvars_s(s, &args, v)?
    } else {
        v.clone()
    };
    if !may_assign(s, t_fn, &v)? {
        return Ok(LBool::Undef);
    }
    if !def_eq_occurs_check(s, d, mvar_id, &v)? {
        return Ok(LBool::Undef);
    }
    if d.mvars_to_check_type.iter().any(|m| m == mvar_id) {
        let decl = crate::meta::imports::mvar_id_get_decl(meta(s), mvar_id.clone())?;
        let ty = decl.r#type().clone();
        let vt = crate::meta::imports::infer_type(meta(s), v.clone())?;
        if crate::data::vocab::expr::has_expr_mvar(&vt) {
            d.assigned_old.set(true);
        }
        if !is_def_eq_types(meta(s), ty, vt)? {
            return Ok(LBool::False);
        }
    }
    def_eq_assign(s, d, mvar_id, v)?;
    Ok(LBool::True)
}

/// `DefEqM.occursCheck mvarId s`: assigning `mvarId := s` does not create a cyclic assignment
/// (`mvarId` does not occur in `s`, through assigned metavariables): `?n =?= ?n * ?n` must not
/// assign `?n`. Skipped when matching, where the assignable metavariables are newer than the
/// target's terms (see `DefEqM.Context.mvarsNew`).
fn def_eq_occurs_check(s: &mut SymM<'_>, d: &DefEq, mvar_id: &MVarId, v: &Expr) -> Res<bool> {
    if !d.unify {
        return Ok(true);
    }
    crate::sym::occurs_check::occurs_check(s, mvar_id, v)
}

/// `isDefEqAppDefault t s`.
fn is_def_eq_app_default(s: &mut SymM<'_>, d: &DefEq, t: &Expr, v: &Expr) -> Res<bool> {
    let ExprView::App { r#fn: f1, arg: a1 } = t.view() else {
        return if is_app(v) {
            Ok(false)
        } else {
            is_def_eq_main(s, d, t, v)
        };
    };
    let ExprView::App { r#fn: f2, arg: a2 } = v.view() else {
        return Ok(false);
    };
    if !is_def_eq_app_default(s, d, f1, f2)? {
        return Ok(false);
    }
    is_def_eq_main(s, d, a1, a2)
}

/// `tryAssignUnassigned t s`: an unassigned assignable metavariable on either side assigned.
fn try_assign_unassigned(s: &mut SymM<'_>, d: &DefEq, t: &Expr, v: &Expr) -> Res<bool> {
    fn go(s: &mut SymM<'_>, d: &DefEq, t: &Expr, v: &Expr) -> Res<bool> {
        let ExprView::Mvar { mvar_id } = t.view() else {
            return Ok(false);
        };
        if mvar_is_assigned(meta(s), mvar_id) {
            return Ok(false);
        }
        if !is_assignable_mvar(s, d, mvar_id)? {
            return Ok(false);
        }
        if !may_assign(s, t, v)? {
            return Ok(false);
        }
        if !def_eq_occurs_check(s, d, mvar_id, v)? {
            return Ok(false);
        }
        def_eq_assign(s, d, mvar_id, v.clone())?;
        Ok(true)
    }
    Ok(go(s, d, t, v)? || go(s, d, v, t)?)
}

/// `isDefEqAppWithInfo t s i info`: proofs skipped, instances by `isDefEqI`.
fn is_def_eq_app_with_info(
    s: &mut SymM<'_>,
    d: &DefEq,
    t: &Expr,
    v: &Expr,
    i: usize,
    info: &ProofInstInfo,
) -> Res<bool> {
    let ExprView::App { r#fn: f1, arg: a1 } = t.view() else {
        return if is_app(v) {
            Ok(false)
        } else {
            is_def_eq_main(s, d, t, v)
        };
    };
    let ExprView::App { r#fn: f2, arg: a2 } = v.view() else {
        return Ok(false);
    };
    if !is_def_eq_app_with_info(s, d, f1, f2, i.saturating_sub(1), info)? {
        return Ok(false);
    }
    match info.args_info().get(i) {
        Some(arg_info) => {
            if arg_info.is_instance() {
                if try_assign_unassigned(s, d, a1, a2)? {
                    Ok(true)
                } else {
                    is_def_eq_i(s, a1.clone(), a2.clone())
                }
            } else if arg_info.is_proof() {
                let _ = try_assign_unassigned(s, d, a1, a2)?;
                Ok(true)
            } else {
                is_def_eq_main(s, d, a1, a2)
            }
        }
        None => is_def_eq_main(s, d, a1, a2),
    }
}

/// `isDefEqApp tFn t s`.
fn is_def_eq_app(s: &mut SymM<'_>, d: &DefEq, t_fn: &Expr, t: &Expr, v: &Expr) -> Res<bool> {
    if !(is_app(t) && is_app(v)) {
        return Ok(false);
    }
    let ExprView::Const { decl_name, .. } = t_fn.view() else {
        return is_def_eq_app_default(s, d, t, v);
    };
    let Some(info) = crate::sym::proof_inst_info::get_proof_inst_info_q(s, decl_name.clone())?
        .get()
        .cloned()
    else {
        return is_def_eq_app_default(s, d, t, v);
    };
    let num_args = t.get_app_num_args();
    is_def_eq_app_with_info(s, d, t, v, num_args.saturating_sub(1), &info)
}

/// `toLBoolM x`.
fn to_lbool(b: bool) -> LBool {
    if b { LBool::True } else { LBool::False }
}

/// `isDefEqOffset t s`: `Nat` numerals and offsets, `undef` when neither side is one.
fn is_def_eq_offset(s: &mut SymM<'_>, d: &DefEq, t: &Expr, v: &Expr) -> Res<LBool> {
    let add_parts = |e: &Expr| -> Option<(Expr, Nat)> {
        match is_offset_opt(e)?.view() {
            OffsetView::Add { e, k } => Some((e.clone(), k.clone())),
            _ => None,
        }
    };
    match (is_nat_value(t), is_nat_value(v)) {
        (Some(v1), Some(v2)) => Ok(to_lbool(v1 == v2)),
        (Some(v1), None) => {
            let Some((s2, k2)) = add_parts(v) else {
                return Ok(LBool::Undef);
            };
            if k2 <= v1 {
                let lit = share(s, crate::data::vocab::expr::mk_nat_lit(v1.sub(&k2)))?;
                Ok(to_lbool(is_def_eq_main(s, d, &lit, &s2)?))
            } else {
                Ok(LBool::False)
            }
        }
        (None, Some(v2)) => {
            let Some((t2, k1)) = add_parts(t) else {
                return Ok(LBool::Undef);
            };
            if k1 <= v2 {
                let lit = share(s, crate::data::vocab::expr::mk_nat_lit(v2.sub(&k1)))?;
                Ok(to_lbool(is_def_eq_main(s, d, &t2, &lit)?))
            } else {
                Ok(LBool::False)
            }
        }
        (None, None) => {
            let Some((t2, k1)) = add_parts(t) else {
                return Ok(LBool::Undef);
            };
            let Some((s2, k2)) = add_parts(v) else {
                return Ok(LBool::Undef);
            };
            if k1 == k2 {
                Ok(to_lbool(is_def_eq_main(s, d, &t2, &s2)?))
            } else if k1 < k2 {
                if k1.is_zero() {
                    return Ok(LBool::Undef);
                }
                let r = share(
                    s,
                    crate::data::vocab::expr3::mk_nat_add(
                        s2,
                        crate::data::vocab::expr::mk_nat_lit(k2.sub(&k1)),
                    ),
                )?;
                Ok(to_lbool(is_def_eq_main(s, d, &t2, &r)?))
            } else {
                if k2.is_zero() {
                    return Ok(LBool::Undef);
                }
                let l = share(
                    s,
                    crate::data::vocab::expr3::mk_nat_add(
                        t2,
                        crate::data::vocab::expr::mk_nat_lit(k1.sub(&k2)),
                    ),
                )?;
                Ok(to_lbool(is_def_eq_main(s, d, &l, &s2)?))
            }
        }
    }
}

/// `isDefEqMain t s` (`isDefEqMainImpl`, the `lean_sym_def_eq` export). Its `whenUndefDo`
/// chains are the matches on each `LBool` check (deciding unless `undef`).
fn is_def_eq_main(s: &mut SymM<'_>, d: &DefEq, t: &Expr, v: &Expr) -> Res<bool> {
    if crate::sym::expr_ptr::is_same_expr(t, v) {
        return Ok(true);
    }
    let t2 = eta_reduce(t);
    let v2 = eta_reduce(v);
    if !crate::sym::expr_ptr::is_same_expr(t, &t2) || !crate::sym::expr_ptr::is_same_expr(v, &v2) {
        return is_def_eq_main(s, d, &t2, &v2);
    }
    match (t.view(), v.view()) {
        (ExprView::Lit { a0: l1 }, ExprView::Lit { a0: l2 }) => Ok(l1 == l2),
        (ExprView::Sort { u }, ExprView::Sort { u: w }) => is_level_def_eq_s(meta(s), u, w),
        (ExprView::Lam { .. }, ExprView::Lam { .. })
        | (ExprView::ForallE { .. }, ExprView::ForallE { .. }) => is_def_eq_binding_s(s, d, t, v),
        (ExprView::Mdata { expr, .. }, _) => is_def_eq_main(s, d, expr, v),
        (_, ExprView::Mdata { expr, .. }) => is_def_eq_main(s, d, t, expr),
        (ExprView::Fvar { fvar_id: id1 }, ExprView::Fvar { fvar_id: id2 }) => {
            if d.zeta_delta {
                if id1 == id2 {
                    return Ok(true);
                }
                let decl1 = crate::meta::imports::fvar_id_get_decl(meta(s), id1.clone())?;
                let decl2 = crate::meta::imports::fvar_id_get_decl(meta(s), id2.clone())?;
                if !decl_is_let(&decl1) && !decl_is_let(&decl2) {
                    Ok(false)
                } else if decl_index(&decl1) < decl_index(&decl2) {
                    let Some(val2) = crate::sym::sym_m::get_let_value_s_q(s, id2)? else {
                        return Ok(false);
                    };
                    is_def_eq_main(s, d, t, &val2)
                } else {
                    let Some(val1) = crate::sym::sym_m::get_let_value_s_q(s, id1)? else {
                        return Ok(false);
                    };
                    is_def_eq_main(s, d, &val1, v)
                }
            } else {
                Ok(id1 == id2)
            }
        }
        (
            ExprView::Const {
                decl_name: n1,
                us: us1,
            },
            ExprView::Const {
                decl_name: n2,
                us: us2,
            },
        ) => {
            if n1 == n2 {
                is_level_def_eq_list_s(meta(s), us1, us2)
            } else {
                Ok(false)
            }
        }
        (ExprView::Bvar { .. }, _) | (_, ExprView::Bvar { .. }) => {
            crate::sym::sym_m::panic_default(
                s,
                "PANIC at _private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.isDefEqMainImpl Lean.Meta.Sym.Pattern:1170:31: unreachable code has been reached",
            )
        }
        (ExprView::Proj { .. }, _) | (_, ExprView::Proj { .. }) => {
            let msg = crate::m!(
                "unexpected kernel projection term during structural definitional equality",
                crate::core::rt::message::indent_expr(t),
                "\nand",
                crate::core::rt::message::indent_expr(v),
                "\npre-process and fold them as projection applications"
            );
            throw_error(s, msg)
        }
        _ => {
            let t_fn = t.get_app_fn().clone();
            let s_fn = v.get_app_fn().clone();
            if is_assigned_mvar(s, &t_fn) {
                let t2 = instantiate_mvars_s(s, t.clone())?;
                return is_def_eq_main(s, d, &t2, v);
            }
            if is_assigned_mvar(s, &s_fn) {
                let v2 = instantiate_mvars_s(s, v.clone())?;
                return is_def_eq_main(s, d, t, &v2);
            }
            // `whenUndefDo`: each `LBool` check decides unless it is `undef`.
            match try_assign_miller_pattern(s, d, &t_fn, t, v)? {
                LBool::True => return Ok(true),
                LBool::False => return Ok(false),
                LBool::Undef => {}
            }
            match try_assign_miller_pattern(s, d, &s_fn, v, t)? {
                LBool::True => return Ok(true),
                LBool::False => return Ok(false),
                LBool::Undef => {}
            }
            // Zeta-reduce only after the assignments above, so that `?m =?= let x := v; b`
            // assigns the `let`.
            if matches!(t.view(), ExprView::LetE { .. }) {
                let t2 = instantiate_lets(s, t)?;
                return is_def_eq_main(s, d, &t2, v);
            }
            if matches!(v.view(), ExprView::LetE { .. }) {
                let v2 = instantiate_lets(s, v)?;
                return is_def_eq_main(s, d, t, &v2);
            }
            match is_def_eq_offset(s, d, t, v)? {
                LBool::True => return Ok(true),
                LBool::False => return Ok(false),
                LBool::Undef => {}
            }
            if let ExprView::Fvar { fvar_id } = t.view() {
                if !d.zeta_delta {
                    return Ok(false);
                }
                let Some(val1) = crate::sym::sym_m::get_let_value_s_q(s, fvar_id)? else {
                    return Ok(false);
                };
                is_def_eq_main(s, d, &val1, v)
            } else if let ExprView::Fvar { fvar_id } = v.view() {
                if !d.zeta_delta {
                    return Ok(false);
                }
                let Some(val2) = crate::sym::sym_m::get_let_value_s_q(s, fvar_id)? else {
                    return Ok(false);
                };
                is_def_eq_main(s, d, t, &val2)
            } else {
                is_def_eq_app(s, d, &t_fn, t, v)
            }
        }
    }
}

/// `DefEqM.run unify zetaDelta mvarsNew mvarsToCheckType`'s context.
fn def_eq_ctx(
    s: &mut SymM<'_>,
    unify: bool,
    zeta_delta: bool,
    mvars_new: Vec<MVarId>,
    mvars_to_check_type: Vec<MVarId>,
    mvar_counter_saved: Nat,
    assigned_old: bool,
) -> DefEq {
    let n = PersistentArrayExt::size(meta(s).lctx().decls());
    DefEq {
        unify,
        zeta_delta,
        lctx_initial_next_index: Nat::small(n),
        mvars_new,
        mvars_to_check_type,
        mvar_counter_saved,
        assigned_old: std::cell::Cell::new(assigned_old),
    }
}

/// `isDefEqMainImpl t s` (`@[export lean_sym_def_eq]`, which `isDefEqMain`'s `@[extern]` names)
/// as compiled code and the interpreter call it: `DefEqM`'s context read into [`DefEq`].
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.isDefEqMainImpl",
    symbol = "lean_sym_def_eq",
    boxed
)]
pub fn entry_is_def_eq_main_impl(
    m: &mut lean_types::monad::DefEqM<'_>,
    t: Expr,
    v: Expr,
) -> Res<bool> {
    let d = {
        let c = m.ctx().view();
        DefEq {
            unify: c.unify,
            zeta_delta: c.zeta_delta,
            lctx_initial_next_index: c.lctx_initial_next_index.clone(),
            mvars_new: c.mvars_new.iter().cloned().collect(),
            mvars_to_check_type: c.mvars_to_check_type.iter().cloned().collect(),
            mvar_counter_saved: Nat::small(0),
            assigned_old: std::cell::Cell::new(true),
        }
    };
    is_def_eq_main(m.inner_mut(), &d, &t, &v)
}

/// `isDefEqS t s unify zetaDelta mvarsNew mvarsToCheckType`: structural definitional
/// equality, with Miller pattern unification.
pub fn is_def_eq_s(
    s: &mut SymM<'_>,
    t: &Expr,
    v: &Expr,
    unify: bool,
    zeta_delta: bool,
    mvars_new: Vec<MVarId>,
    mvars_to_check_type: Vec<MVarId>,
) -> Res<bool> {
    let d = def_eq_ctx(
        s,
        unify,
        zeta_delta,
        mvars_new,
        mvars_to_check_type,
        Nat::small(0),
        true,
    );
    is_def_eq_main(s, &d, t, v)
}

// ----- Phase 2 and the entry points

/// `noPending`.
fn no_pending(u: &Unify<'_>) -> bool {
    u.e_pending.is_empty() && u.u_pending.is_empty() && u.i_pending.is_empty()
}

/// `instantiateLevelParamsS e paramNames us`: shared without the checks (`e` may have loose
/// bound variables).
fn instantiate_level_params_s(
    s: &mut SymM<'_>,
    e: &Expr,
    param_names: &lean_types::List<Name>,
    us: &lean_types::List<Level>,
) -> Res<Expr> {
    let e2 = crate::meta::imports::expr_instantiate_level_params(e, param_names, us);
    share_common_without_checks_fresh(s, e2)
}

/// A Rust vector as a Lean list.
fn to_list<T: Value + Clone>(v: &[T]) -> lean_types::List<T> {
    let mut l = lean_types::List::nil();
    for x in v.iter().rev() {
        l = lean_types::List::cons(x.clone(), l);
    }
    l
}

/// `MkPreResultResult` (private). `new_mvars` are all the metavariables created for unassigned
/// pattern variables, `inst_mvars` included.
enum PreResult {
    Failed,
    Success {
        mvars_to_check_type: Vec<MVarId>,
        inst_mvars: Vec<MVarId>,
        new_mvars: Vec<MVarId>,
    },
}

/// `mkPreResult`: the assignments made arguments, a metavariable for each unassigned pattern
/// variable (an instance synthesized when possible), the types to check checked.
fn mk_pre_result(s: &mut SymM<'_>, u: &mut Unify<'_>) -> Res<PreResult> {
    let mut us = Vec::with_capacity(u.u_assignment.len());
    for a in u.u_assignment.clone() {
        us.push(match a {
            Some(v) => v,
            None => crate::meta::imports::mk_fresh_level_mvar(meta(s))?,
        });
    }
    let pattern = u.pattern;
    let us_l = to_list(&us);
    let level_params = pattern.level_params().clone();
    let var_types = pattern.var_types().clone();
    let e_assignment = u.e_assignment.clone();
    let t_pending = u.t_pending.clone();
    let mut args: Vec<Expr> = Vec::new();
    let mut mvars_to_check_type = Vec::new();
    let mut inst_mvars = Vec::new();
    let mut new_mvars = Vec::new();
    let var_type = |i: usize| match var_types.get(i) {
        Some(t) => t.clone(),
        None => {
            lean_panic("Error: index out of bounds");
            Expr::bvar(Nat::small(0))
        }
    };
    for (i, a) in e_assignment.iter().enumerate() {
        if let Some(val) = a {
            if t_pending.contains(&i) {
                let ty = instantiate_level_params_s(s, &var_type(i), &level_params, &us_l)?;
                let ty = instantiate_rev_beta_s(s, &ty, &LArray::from_vec(args.clone()))?;
                let val_type = crate::meta::imports::infer_type(meta(s), val.clone())?;
                if crate::data::vocab::expr::has_expr_mvar(&val_type) {
                    u.assigned_old = true;
                }
                if !is_def_eq_types(meta(s), ty, val_type)? {
                    return Ok(PreResult::Failed);
                }
            }
            args.push(val.clone());
        } else {
            let ty = instantiate_level_params_s(s, &var_type(i), &level_params, &us_l)?;
            let ty = instantiate_rev_beta_s(s, &ty, &LArray::from_vec(args.clone()))?;
            if pattern_is_instance(pattern, i) {
                let r = crate::meta::synth_instance::exports::try_synth_instance(
                    meta(s),
                    ty.clone(),
                    LOption::none(),
                )?;
                if let LOptionView::Some { a0 } = r.view() {
                    let v = share_common(s, a0.clone())?;
                    args.push(v);
                    continue;
                }
            }
            let mvar = crate::meta::imports::mk_fresh_expr_mvar(
                meta(s),
                Some(ty),
                lean_types::lean::metavar_context::MetavarKind::Natural,
                Name::anonymous(),
            )?;
            let mvar = share_common(s, mvar)?;
            let id = mvar_id_bang(&mvar);
            new_mvars.push(id.clone());
            if pattern_is_instance(pattern, i) {
                inst_mvars.push(id.clone());
            }
            if let Some(mask) = pattern.check_type_mask_q().get() {
                let b = match mask.get(i) {
                    Some(b) => b.get(),
                    None => {
                        lean_panic("Error: index out of bounds");
                        false
                    }
                };
                if b {
                    mvars_to_check_type.push(id);
                }
            }
            args.push(mvar);
        }
    }
    u.args = args;
    u.us = us;
    Ok(PreResult::Success {
        mvars_to_check_type,
        inst_mvars,
        new_mvars,
    })
}

/// `instantiateNewMVarTypes newMVars`: the types of the metavariables `mkPreResult` created that are
/// still unassigned (e.g., the new goals of `BackwardRule.apply`) instantiated. `mkPreResult`
/// builds their types before the pending constraints are processed, which may assign the
/// metavariables these types mention: `le_forall`'s pattern `p ⊑ ∀ x : β, q x` creates the goal
/// `?h : ∀ x : ?β, p ⊑ ?q x` before `?β` and `?q` are assigned.
fn instantiate_new_mvar_types(s: &mut SymM<'_>, new_mvars: &[MVarId]) -> Res<()> {
    for id in new_mvars {
        if mvar_is_assigned(meta(s), id) {
            continue;
        }
        let ty = crate::meta::imports::mvar_id_get_decl(meta(s), id.clone())?
            .r#type()
            .clone();
        let ty2 = instantiate_mvars_s(s, ty.clone())?;
        if !crate::sym::expr_ptr::is_same_expr(&ty, &ty2) {
            crate::meta::meta_basic::exports::mvar_id_set_type(meta(s), id.clone(), ty2)?;
        }
    }
    Ok(())
}

/// `processPendingLevel`.
fn process_pending_level(s: &mut SymM<'_>, u: &mut Unify<'_>) -> Res<bool> {
    if u.u_pending.is_empty() {
        return Ok(true);
    }
    let params = u.pattern.level_params().clone();
    let us = to_list(&u.us);
    for (l, v) in u.u_pending.clone() {
        let l = crate::data::vocab::level::instantiate_params(l, params.clone(), us.clone());
        if !is_level_def_eq_s(meta(s), &l, &v)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `processPendingInst`.
fn process_pending_inst(s: &mut SymM<'_>, u: &mut Unify<'_>) -> Res<bool> {
    if u.i_pending.is_empty() {
        return Ok(true);
    }
    let params = u.pattern.level_params().clone();
    let us = to_list(&u.us);
    let args = LArray::from_vec(u.args.clone());
    for (t, v) in u.i_pending.clone() {
        let t = instantiate_level_params_s(s, &t, &params, &us)?;
        let t = instantiate_rev_beta_s(s, &t, &args)?;
        if !is_def_eq_i(s, t, v)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `processPendingExpr mvarsToCheckType`.
fn process_pending_expr(
    s: &mut SymM<'_>,
    u: &mut Unify<'_>,
    mvars_to_check_type: &[MVarId],
) -> Res<bool> {
    if u.e_pending.is_empty() {
        return Ok(true);
    }
    let params = u.pattern.level_params().clone();
    let us = to_list(&u.us);
    let args = LArray::from_vec(u.args.clone());
    let mvars_new = if u.unify {
        Vec::new()
    } else {
        let mctx = meta(s).mctx();
        u.args
            .iter()
            .filter_map(|a| match a.view() {
                ExprView::Mvar { mvar_id } => match mctx.decls().find(mvar_id) {
                    Some(decl) if *decl.index() >= u.mvar_counter_saved => Some(mvar_id.clone()),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    };
    let d = def_eq_ctx(
        s,
        u.unify,
        u.zeta_delta,
        mvars_new,
        mvars_to_check_type.to_vec(),
        u.mvar_counter_saved.clone(),
        u.assigned_old,
    );
    for (t, v) in u.e_pending.clone() {
        let t = instantiate_level_params_s(s, &t, &params, &us)?;
        let t = instantiate_rev_beta_s(s, &t, &args)?;
        if !is_def_eq_main(s, &d, &t, &v)? {
            u.assigned_old = d.assigned_old.get();
            return Ok(false);
        }
    }
    u.assigned_old = d.assigned_old.get();
    Ok(true)
}

/// `processPending mvarsToCheckType`.
fn process_pending(
    s: &mut SymM<'_>,
    u: &mut Unify<'_>,
    mvars_to_check_type: &[MVarId],
) -> Res<bool> {
    if no_pending(u) {
        return Ok(true);
    }
    Ok(process_pending_level(s, u)?
        && process_pending_inst(s, u)?
        && process_pending_expr(s, u, mvars_to_check_type)?)
}

/// `main p e unify zetaDelta`.
fn main(
    s: &mut SymM<'_>,
    p: &Pattern,
    e: &Expr,
    unify: bool,
    zeta_delta: bool,
) -> Res<Option<MatchUnifyResult>> {
    // `UnifyM.run`.
    let mvar_counter_saved = meta(s).mctx().mvar_counter().clone();
    let mut u = Unify {
        pattern: p,
        unify,
        zeta_delta,
        mvar_counter_saved,
        e_assignment: vec![None; p.var_types().len()],
        u_assignment: vec![None; p.level_params().iter().count()],
        e_pending: Vec::new(),
        u_pending: Vec::new(),
        i_pending: Vec::new(),
        t_pending: Vec::new(),
        u_delayed: Vec::new(),
        us: Vec::new(),
        args: Vec::new(),
        assigned_old: false,
    };
    if !(process(s, &mut u, p.pattern(), e)? && process_delayed_levels(s, &mut u)?) {
        return Ok(None);
    }
    match mk_pre_result(s, &mut u)? {
        PreResult::Failed => Ok(None),
        PreResult::Success {
            mvars_to_check_type,
            inst_mvars,
            new_mvars,
        } => {
            if !process_pending(s, &mut u, &mvars_to_check_type)? {
                return Ok(None);
            }
            // An instance may still be assigned while processing pending constraints; only those
            // that remain unresolved are reported, so that the caller decides whether that is
            // fatal.
            let unresolved: Vec<MVarId> = inst_mvars
                .into_iter()
                .filter(|m| !mvar_is_assigned(meta(s), m))
                .collect();
            instantiate_new_mvar_types(s, &new_mvars)?;
            Ok(Some(MatchUnifyResult::mk(
                to_list(&u.us),
                LArray::from_vec(u.args),
                u.assigned_old,
                LArray::from_vec(unresolved),
            )))
        }
    }
}

/// `p.match? e zetaDelta`: purely syntactic matching (metavariables of `e` are atoms).
pub fn pattern_match_q(
    s: &mut SymM<'_>,
    p: &Pattern,
    e: &Expr,
    zeta_delta: bool,
) -> Res<Option<MatchUnifyResult>> {
    main(s, p, e, false, zeta_delta)
}

/// `p.unify? e zetaDelta`: matching that may assign the metavariables of `e`.
pub fn pattern_unify_q(
    s: &mut SymM<'_>,
    p: &Pattern,
    e: &Expr,
    zeta_delta: bool,
) -> Res<Option<MatchUnifyResult>> {
    main(s, p, e, true, zeta_delta)
}

/// `e.mvarId!`: the metavariable, or Lean's panic and `default` (the anonymous id).
fn mvar_id_bang(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => {
            lean_panic("PANIC at Lean.Expr.mvarId! Lean.Expr:1078:14: mvar expected");
            MVarId::mk(Name::anonymous())
        }
    }
}

/// `e.isApp`.
fn is_app(e: &Expr) -> bool {
    matches!(e.view(), ExprView::App { .. })
}

/// `e.consumeMData`.
fn consume_m_data(e: &Expr) -> Expr {
    let mut e = e.clone();
    while let ExprView::Mdata { expr, .. } = e.view() {
        let b = expr.clone();
        e = b;
    }
    e
}

// ----- C entries (the compiled signatures' argument forms)

/// `p.match? e zetaDelta`.
#[lean_obj::lean_export("Lean.Meta.Sym.Pattern.match?", boxed)]
pub fn entry_pattern_match_q(
    s: &mut SymM<'_>,
    p: Pattern,
    e: Expr,
    zeta_delta: bool,
) -> Res<LOption<MatchUnifyResult>> {
    Ok(LOption::from_option(pattern_match_q(
        s, &p, &e, zeta_delta,
    )?))
}

/// `p.unify? e zetaDelta`.
#[lean_obj::lean_export("Lean.Meta.Sym.Pattern.unify?", boxed)]
pub fn entry_pattern_unify_q(
    s: &mut SymM<'_>,
    p: Pattern,
    e: Expr,
    zeta_delta: bool,
) -> Res<LOption<MatchUnifyResult>> {
    Ok(LOption::from_option(pattern_unify_q(
        s, &p, &e, zeta_delta,
    )?))
}

/// `isDefEqS t s unify zetaDelta mvarsNew mvarsToCheckType`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Sym.isDefEqS", boxed)]
pub fn entry_is_def_eq_s(
    s: &mut SymM<'_>,
    t: Expr,
    v: Expr,
    unify: bool,
    zeta_delta: bool,
    mvars_new: LArray<MVarId>,
    mvars_to_check_type: LArray<MVarId>,
) -> Res<bool> {
    is_def_eq_s(
        s,
        &t,
        &v,
        unify,
        zeta_delta,
        mvars_new.iter().cloned().collect(),
        mvars_to_check_type.iter().cloned().collect(),
    )
}

/// `isDefEqTypes α β` (v4.38: runs in `DefEqM`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.isDefEqTypes",
    boxed,
    red_arg(x0, x1, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void),
    red_arg_boxed
)]
pub fn entry_is_def_eq_types(m: &mut lean_types::monad::DefEqM<'_>, a: Expr, b: Expr) -> Res<bool> {
    is_def_eq_types(m.inner_mut().inner_mut(), a, b)
}

// ----- Building patterns (`mkPatternFrom*`)

/// `uvarPrefix`'s `i`th universe variable, `_uvar.i`.
fn uvar(i: usize) -> Name {
    Name::num(uvar_prefix(), Nat::from_u64(i as u64))
}

/// A Lean list from a vector.
fn list_of<T: Value + Clone>(v: Vec<T>) -> lean_types::List<T> {
    let mut l = lean_types::List::nil();
    for x in v.into_iter().rev() {
        l = lean_types::List::cons(x, l);
    }
    l
}

/// `preprocessDeclPattern declName zetaReduceLHSOnly num?`: the theorem's type with its universe
/// parameters renamed `_uvar.i`, preprocessed (`num?` binders the pattern variables) and its
/// levels normalized.
pub fn preprocess_decl_pattern(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    zeta_reduce_lhs_only: bool,
    num: Option<usize>,
) -> Res<(Vec<Name>, Expr)> {
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let cv = crate::data::vocab::declaration::to_constant_val(&info);
    let n = cv.level_params().iter().count();
    let level_params: Vec<Name> = (0..n).map(uvar).collect();
    let us = list_of(
        level_params
            .iter()
            .map(|p| Level::param(p.clone()))
            .collect(),
    );
    let ty = crate::meta::imports::instantiate_type_level_params(m, cv, us)?;
    let ty = crate::sym::proof_inst_info::preprocess_type(m, ty, zeta_reduce_lhs_only, false, num)?;
    let ty = crate::sym::util::entry_normalize_levels(m.inner_mut(), ty)?;
    Ok((level_params, ty))
}

/// `preprocessExprPattern e levelParams₀ zetaReduceLHSOnly num?`.
pub fn preprocess_expr_pattern(
    m: &mut MetaM<'_>,
    e: &Expr,
    level_params0: &lean_types::List<Name>,
    zeta_reduce_lhs_only: bool,
    num: Option<usize>,
) -> Res<(Vec<Name>, Expr)> {
    let ty = crate::meta::imports::infer_type(m, e.clone())?;
    let n = level_params0.iter().count();
    let level_params: Vec<Name> = (0..n).map(uvar).collect();
    let us = list_of(
        level_params
            .iter()
            .map(|p| Level::param(p.clone()))
            .collect(),
    );
    let ty = crate::meta::imports::expr_instantiate_level_params(&ty, level_params0, &us);
    let ty = crate::sym::proof_inst_info::preprocess_type(m, ty, zeta_reduce_lhs_only, false, num)?;
    let ty = crate::sym::util::entry_normalize_levels(m.inner_mut(), ty)?;
    Ok((level_params, ty))
}

/// `mkCheckTypeMask pattern numPatternVars`: the pattern variables whose type must be checked
/// (those not only arguments of applications).
pub fn mk_check_type_mask(pattern: &Expr, num_pattern_vars: usize) -> Vec<bool> {
    fn go(e: &Expr, offset: usize, is_arg: bool, mask: &mut Vec<bool>) {
        match e.view() {
            ExprView::App { r#fn: f, arg: a } => {
                go(a, offset, true, mask);
                go(f, offset, is_arg, mask);
            }
            ExprView::LetE { .. } => {
                lean_panic(
                    "PANIC at _private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.mkCheckTypeMask.go Lean.Meta.Sym.Pattern:167:18: unreachable code has been reached",
                );
                // The panic's value is the default function, which returns an empty array.
                mask.clear();
            }
            ExprView::Mdata { expr, .. } => go(expr, offset, is_arg, mask),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                go(body, offset + 1, false, mask);
                go(binder_type, offset, false, mask);
            }
            ExprView::Bvar { de_bruijn_index } => {
                let idx = bvar_idx(de_bruijn_index);
                if idx >= offset && !is_arg {
                    let idx = idx - offset;
                    let n = mask.len();
                    let i = n.saturating_sub(idx).saturating_sub(1);
                    if i < n {
                        mask[i] = true;
                    }
                }
            }
            _ => {}
        }
    }
    let mut mask = vec![false; num_pattern_vars];
    go(pattern, 0, false, &mut mask);
    mask
}

/// `mkProofInstInfoMapFor pattern`: the proof/instance information of the functions of the
/// pattern that have a proof or instance argument.
fn mk_proof_inst_info_map_for(
    m: &mut MetaM<'_>,
    pattern: &Expr,
) -> Res<AssocList<Name, ProofInstInfo>> {
    let mut fn_infos = AssocList::<Name, ProofInstInfo>::nil();
    for decl_name in get_used_constants(pattern) {
        if let Some(info) =
            crate::sym::proof_inst_info::mk_proof_inst_info_q(m, decl_name.clone())?.get()
        {
            fn_infos = AssocList::cons(decl_name, info.clone(), fn_infos);
        }
    }
    Ok(fn_infos)
}

/// `e.getUsedConstants`: the constants of `e`, each once.
fn get_used_constants(e: &Expr) -> Vec<Name> {
    fn visit(e: &Expr, seen: &mut std::collections::HashSet<usize>, out: &mut Vec<Name>) {
        if !seen.insert(e.obj().addr()) {
            return;
        }
        match e.view() {
            ExprView::Const { decl_name, .. } => {
                if !out.contains(decl_name) {
                    out.push(decl_name.clone());
                }
            }
            ExprView::App { r#fn, arg } => {
                visit(r#fn, seen, out);
                visit(arg, seen, out);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                visit(binder_type, seen, out);
                visit(body, seen, out);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                visit(r#type, seen, out);
                visit(value, seen, out);
                visit(body, seen, out);
            }
            ExprView::Mdata { expr, .. } => visit(expr, seen, out),
            ExprView::Proj { r#struct, .. } => visit(r#struct, seen, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    visit(e, &mut std::collections::HashSet::new(), &mut out);
    out
}

/// `mkPatternCore type levelParams varTypes pattern`.
pub fn mk_pattern_core(
    m: &mut MetaM<'_>,
    ty: &Expr,
    level_params: &[Name],
    var_types: Vec<Expr>,
    pattern: Expr,
) -> Res<Pattern> {
    let fn_infos = mk_proof_inst_info_map_for(m, &pattern)?;
    let mask = mk_check_type_mask(&pattern, var_types.len());
    let check_type_mask = if mask.iter().all(|b| !b) {
        LOption::none()
    } else {
        LOption::some(LArray::from_vec(
            mask.into_iter().map(lean_types::Boxed::new).collect(),
        ))
    };
    let n = var_types.len();
    let var_infos =
        m.forall_telescope_aux_aux(false, Some(n), ty.clone(), false, false, |m, xs, _| {
            crate::sym::proof_inst_info::mk_proof_inst_arg_info_q(m, xs)
        })?;
    Ok(Pattern::mk(
        list_of(level_params.to_vec()),
        LArray::from_vec(var_types),
        var_infos,
        pattern,
        fn_infos,
        check_type_mask,
    ))
}

/// `mkPatternFromType levelParams type num?`: at most `num?` leading `∀`s stripped.
pub fn mk_pattern_from_type(
    m: &mut MetaM<'_>,
    level_params: &[Name],
    ty: &Expr,
    num: Option<usize>,
) -> Res<Pattern> {
    let num = num.unwrap_or(10_000_000);
    let mut var_types = Vec::new();
    let mut p = ty.clone();
    while var_types.len() < num {
        let ExprView::ForallE {
            binder_type, body, ..
        } = p.view()
        else {
            break;
        };
        var_types.push(binder_type.clone());
        let b = body.clone();
        p = b;
    }
    mk_pattern_core(m, ty, level_params, var_types, p)
}

/// `mkPatternFromDecl declName num?`.
#[allow(unreachable_code)]
pub fn mk_pattern_from_decl(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    num: Option<usize>,
) -> Res<Pattern> {
    let (level_params, ty) = preprocess_decl_pattern(m, decl_name, false, num)?;
    mk_pattern_from_type(m, &level_params, &ty, num)
}

/// `mkPatternFromExpr e levelParams num?`.
pub fn mk_pattern_from_expr(
    m: &mut MetaM<'_>,
    e: &Expr,
    level_params: &lean_types::List<Name>,
    num: Option<usize>,
) -> Res<Pattern> {
    let (level_params, ty) = preprocess_expr_pattern(m, e, level_params, false, num)?;
    mk_pattern_from_type(m, &level_params, &ty, num)
}

/// `mkPatternFromTypeWithKey levelParams type selectKey`: every leading `∀` stripped, the
/// pattern the key `selectKey` extracts from the remaining type.
pub fn mk_pattern_from_type_with_key<A>(
    m: &mut MetaM<'_>,
    level_params: &[Name],
    ty: &Expr,
    select_key: impl FnOnce(&mut MetaM<'_>, &Expr) -> Res<(Expr, A)>,
) -> Res<(Pattern, A)> {
    let mut var_types = Vec::new();
    let mut p = ty.clone();
    while let ExprView::ForallE {
        binder_type, body, ..
    } = p.view()
    {
        var_types.push(binder_type.clone());
        let b = body.clone();
        p = b;
    }
    let (key, a) = select_key(m, &p)?;
    let pattern = mk_pattern_core(m, ty, level_params, var_types, key)?;
    Ok((pattern, a))
}

/// `mkPatternFromTypeWithKey.go pattern varTypes` (private) as compiled code calls it: `pattern`'s
/// remaining quantifiers' types recorded after `varTypes`, then `selectKey` (a Lean
/// `Expr → MetaM (Expr × α)`) on its body, and the pattern of the first component for the whole
/// `type`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.mkPatternFromTypeWithKey.go", erased = [0], boxed)]
pub fn mk_pattern_from_type_with_key_go(
    m: &mut MetaM<'_>,
    level_params: lean_types::List<Name>,
    ty: Expr,
    select_key: lean_obj::Obj,
    pattern: Expr,
    var_types: LArray<Expr>,
) -> Res<lean_types::Prod<Pattern, lean_obj::Obj>> {
    use lean_types::ProdApi as _;
    let mut var_types: Vec<Expr> = var_types.iter().cloned().collect();
    let mut p = pattern;
    while let ExprView::ForallE {
        binder_type, body, ..
    } = p.view()
    {
        var_types.push(binder_type.clone());
        let b = body.clone();
        p = b;
    }
    let r = lean_obj::closure::Closure::cast_ref(&select_key)
        .call(m, vec![p.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let r = lean_types::Prod::<Expr, lean_obj::Obj>::from_obj(r);
    let (key, a) = (r.fst().clone(), r.snd().clone());
    let level_params: Vec<Name> = level_params.iter().cloned().collect();
    let pattern = mk_pattern_core(m, &ty, &level_params, var_types, key)?;
    Ok(lean_types::Prod::new(pattern, a))
}

/// `mkPatternFromTypeWithKey.go` (private), the `_redArg` form (its erased `α` dropped, the
/// arguments as objects).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.mkPatternFromTypeWithKey.go._redArg",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn mk_pattern_from_type_with_key_go_red_arg(
    m: &mut MetaM<'_>,
    level_params: lean_obj::Obj,
    ty: lean_obj::Obj,
    select_key: lean_obj::Obj,
    pattern: lean_obj::Obj,
    var_types: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    mk_pattern_from_type_with_key_go(
        m,
        lean_types::List::<Name>::from_obj(level_params),
        Expr::from_obj(ty),
        select_key,
        Expr::from_obj(pattern),
        LArray::<Expr>::from_obj(var_types),
    )
    .map(lean_obj::Value::into_obj)
}

/// `mkPatternFromDeclWithKey declName selectKey zetaReduceLHSOnly`.
pub fn mk_pattern_from_decl_with_key<A>(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    select_key: impl FnOnce(&mut MetaM<'_>, &Expr) -> Res<(Expr, A)>,
    zeta_reduce_lhs_only: bool,
) -> Res<(Pattern, A)> {
    let (level_params, ty) = preprocess_decl_pattern(m, decl_name, zeta_reduce_lhs_only, None)?;
    mk_pattern_from_type_with_key(m, &level_params, &ty, select_key)
}

/// `mkPatternFromExprWithKey e levelParams selectKey zetaReduceLHSOnly`.
pub fn mk_pattern_from_expr_with_key<A>(
    m: &mut MetaM<'_>,
    e: &Expr,
    level_params: &lean_types::List<Name>,
    select_key: impl FnOnce(&mut MetaM<'_>, &Expr) -> Res<(Expr, A)>,
    zeta_reduce_lhs_only: bool,
) -> Res<(Pattern, A)> {
    let (level_params, ty) =
        preprocess_expr_pattern(m, e, level_params, zeta_reduce_lhs_only, None)?;
    mk_pattern_from_type_with_key(m, &level_params, &ty, select_key)
}

/// `mkEqPatternFromDecl declName`: the pattern of the left-hand side of an equational
/// theorem, and its right-hand side.
pub fn mk_eq_pattern_from_decl(m: &mut MetaM<'_>, decl_name: &Name) -> Res<(Pattern, Expr)> {
    mk_pattern_from_decl_with_key(
        m,
        decl_name,
        |m, ty| {
            let (f, args) = spine(ty);
            match app_of(&f, &args, EQ.get(), 3) {
                Some([_, lhs, rhs]) => Ok((lhs.clone(), rhs.clone())),
                _ => {
                    let msg = crate::m!(
                        "conclusion is not an equality",
                        crate::core::rt::message::indent_expr(ty)
                    );
                    crate::meta::imports::throw_error_meta(m, msg)
                }
            }
        },
        true,
    )
}

/// `mkPatternFromDecl declName num?` (the compiled signature's argument forms).
#[lean_obj::lean_export("Lean.Meta.Sym.mkPatternFromDecl", boxed)]
pub fn entry_mk_pattern_from_decl(
    m: &mut MetaM<'_>,
    decl_name: Name,
    num: LOption<Nat>,
) -> Res<Pattern> {
    let num = num
        .get()
        .map(|n| n.to_u64().map_or(usize::MAX, |v| v as usize));
    mk_pattern_from_decl(m, &decl_name, num)
}

/// `mkPatternFromExpr e levelParams num?` (the compiled signature's argument forms).
#[lean_obj::lean_export("Lean.Meta.Sym.mkPatternFromExpr", boxed)]
pub fn entry_mk_pattern_from_expr(
    m: &mut MetaM<'_>,
    e: Expr,
    level_params: &lean_types::List<Name>,
    num: LOption<Nat>,
) -> Res<Pattern> {
    let num = num
        .get()
        .map(|n| n.to_u64().map_or(usize::MAX, |v| v as usize));
    mk_pattern_from_expr(m, &e, level_params, num)
}

/// `mkEqPatternFromDecl declName` (the compiled signature's argument forms).
#[lean_obj::lean_export("Lean.Meta.Sym.mkEqPatternFromDecl", boxed)]
pub fn entry_mk_eq_pattern_from_decl(
    m: &mut MetaM<'_>,
    decl_name: Name,
) -> Res<lean_types::Prod<Pattern, Expr>> {
    let (p, rhs) = mk_eq_pattern_from_decl(m, &decl_name)?;
    Ok(lean_types::Prod::new(p, rhs))
}

/// `preprocessDeclPattern declName zetaReduceLHSOnly` (the compiled signature's forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.preprocessDeclPattern",
    boxed
)]
pub fn entry_preprocess_decl_pattern(
    m: &mut MetaM<'_>,
    decl_name: Name,
    zeta_reduce_lhs_only: bool,
    num: LOption<Nat>,
) -> Res<lean_types::Prod<lean_types::List<Name>, Expr>> {
    let num = num
        .get()
        .map(|n| n.to_u64().map_or(usize::MAX, |n| n as usize));
    let (ps, ty) = preprocess_decl_pattern(m, &decl_name, zeta_reduce_lhs_only, num)?;
    Ok(lean_types::Prod::new(list_of(ps), ty))
}

/// `preprocessExprPattern e levelParams₀ zetaReduceLHSOnly` (the compiled signature's forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.preprocessExprPattern",
    boxed
)]
pub fn entry_preprocess_expr_pattern(
    m: &mut MetaM<'_>,
    e: Expr,
    level_params0: &lean_types::List<Name>,
    zeta_reduce_lhs_only: bool,
    num: LOption<Nat>,
) -> Res<lean_types::Prod<lean_types::List<Name>, Expr>> {
    let num = num
        .get()
        .map(|n| n.to_u64().map_or(usize::MAX, |n| n as usize));
    let (ps, ty) = preprocess_expr_pattern(m, &e, level_params0, zeta_reduce_lhs_only, num)?;
    Ok(lean_types::Prod::new(list_of(ps), ty))
}

/// `mkCheckTypeMask pattern numPatternVars` (the compiled signature's forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.mkCheckTypeMask",
    boxed
)]
pub fn entry_mk_check_type_mask(
    pattern: &Expr,
    num_pattern_vars: Nat,
) -> LArray<lean_types::Boxed<bool>> {
    let n = num_pattern_vars.to_u64().map_or(usize::MAX, |v| v as usize);
    LArray::from_vec(
        mk_check_type_mask(pattern, n)
            .into_iter()
            .map(lean_types::Boxed::new)
            .collect(),
    )
}

/// `mkPatternCore type levelParams varTypes pattern` (the compiled signature's forms).
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.mkPatternCore", boxed)]
pub fn entry_mk_pattern_core(
    m: &mut MetaM<'_>,
    ty: Expr,
    level_params: lean_types::List<Name>,
    var_types: LArray<Expr>,
    pattern: Expr,
) -> Res<Pattern> {
    let ps: Vec<Name> = level_params.iter().cloned().collect();
    mk_pattern_core(m, &ty, &ps, var_types.iter().cloned().collect(), pattern)
}

/// `mkProofInstInfoMapFor pattern` (the compiled signature's forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.mkProofInstInfoMapFor",
    boxed
)]
pub fn entry_mk_proof_inst_info_map_for(
    m: &mut MetaM<'_>,
    pattern: Expr,
) -> Res<AssocList<Name, ProofInstInfo>> {
    mk_proof_inst_info_map_for(m, &pattern)
}

/// `mkPatternFromType levelParams type num?` (the compiled signature's forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.mkPatternFromType",
    boxed
)]
pub fn entry_mk_pattern_from_type(
    m: &mut MetaM<'_>,
    level_params: lean_types::List<Name>,
    ty: Expr,
    num: &LOption<Nat>,
) -> Res<Pattern> {
    let ps: Vec<Name> = level_params.iter().cloned().collect();
    let num = num
        .get()
        .map(|n| n.to_u64().map_or(usize::MAX, |v| v as usize));
    mk_pattern_from_type(m, &ps, &ty, num)
}

/// A compiled `selectKey : Expr → MetaM (Expr × α)`.
fn compiled_select_key(
    f: &lean_obj::closure::Closure,
) -> impl FnOnce(&mut MetaM<'_>, &Expr) -> Res<(Expr, lean_obj::Obj)> + '_ {
    move |m, e| {
        use lean_obj::Value;
        let r = f
            .call(m, vec![e.clone().into_obj()])
            .map_err(Exception::from_obj)?;
        let r: lean_types::Prod<Expr, lean_obj::Obj> = Value::from_obj(r);
        Ok((r.fst().clone(), r.snd().clone()))
    }
}

/// `mkPatternFromDeclWithKey declName selectKey zetaReduceLHSOnly` for a compiled `selectKey`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkPatternFromDeclWithKey", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_mk_pattern_from_decl_with_key(
    m: &mut MetaM<'_>,
    decl_name: Name,
    select_key: lean_obj::Obj,
    zeta_reduce_lhs_only: bool,
) -> Res<lean_types::Prod<Pattern, lean_obj::Obj>> {
    let f: lean_obj::closure::Closure = lean_obj::Value::from_obj(select_key);
    let (p, a) = mk_pattern_from_decl_with_key(
        m,
        &decl_name,
        compiled_select_key(&f),
        zeta_reduce_lhs_only,
    )?;
    Ok(lean_types::Prod::new(p, a))
}

/// `mkPatternFromExprWithKey e levelParams selectKey zetaReduceLHSOnly` for a compiled `selectKey`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkPatternFromExprWithKey", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_mk_pattern_from_expr_with_key(
    m: &mut MetaM<'_>,
    e: Expr,
    level_params: &lean_types::List<Name>,
    select_key: lean_obj::Obj,
    zeta_reduce_lhs_only: bool,
) -> Res<lean_types::Prod<Pattern, lean_obj::Obj>> {
    let f: lean_obj::closure::Closure = lean_obj::Value::from_obj(select_key);
    let (p, a) = mk_pattern_from_expr_with_key(
        m,
        &e,
        level_params,
        compiled_select_key(&f),
        zeta_reduce_lhs_only,
    )?;
    Ok(lean_types::Prod::new(p, a))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.uvarPrefix", module = "Lean.Meta.Sym.Pattern")] pub c_l_private_lean_meta_sym_pattern_0_lean_meta_sym_uvarprefix "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.uvarPrefix" = {
        let x_1 = c_l_private_lean_meta_sym_pattern_0_lean_meta_sym_uvarprefix_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_sym_pattern_0_lean_meta_sym_uvarprefix_closed_0 "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.uvarPrefix._closed_0" = {
        let x_1 = s("_uvar");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_sym_pattern_0_lean_meta_sym_uvarprefix_closed_1 "_private.Lean.Meta.Sym.Pattern.0.Lean.Meta.Sym.uvarPrefix._closed_1" = {
        let x_1 = c_l_private_lean_meta_sym_pattern_0_lean_meta_sym_uvarprefix_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
