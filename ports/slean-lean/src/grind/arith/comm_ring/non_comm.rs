//! Ports of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommRingM.lean` and
//! `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommSemiringM.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the non-commutative (semi)rings' records
//! (`NonCommRingM.getRing`, `NonCommSemiringM.getSemiring`, their updates) and the (semi)ring of
//! each term.
//!
//! Safe code over lean-types handles; entries from export!.

use super::ring_m::{arr_modify, get_prime, modify_with};
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, report_issue, throw_error};
use crate::m;
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{Ring, Semiring};
use lean_types::monad::{GoalM, NonCommRingM, NonCommSemiringM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

/// `NonCommRingM.getRing`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommRingM.getRing", boxed)]
pub fn nc_get_ring(m: &mut NonCommRingM<'_>) -> Res<Ring> {
    let s = get_prime(m.inner_mut())?;
    let i = m.ctx().ring_id().to_small().unwrap_or(usize::MAX);
    match s.nc_rings().get(i) {
        Some(r) => Ok(r.clone()),
        None => throw_error(m.inner_mut(), m!("`grind` internal error, invalid ringId")),
    }
}

/// `NonCommRingM.modifyRing f`: `modify' fun s => { s with ncRings := s.ncRings.modify ringId f }`.
pub fn nc_modify_ring(m: &mut NonCommRingM<'_>, f: impl FnOnce(Ring) -> Ring) {
    let id = m.ctx().ring_id().clone();
    modify_with(m.inner_mut(), move |s| {
        let a = s.nc_rings().clone();
        let s = s.with_nc_rings(LArray::new());
        s.with_nc_rings(arr_modify(a, &id, f))
    });
}

/// `NonCommRingM.modifyRing`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommRingM.modifyRing", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_nc_modify_ring(m: &mut NonCommRingM<'_>, f: lean_obj::Obj) -> Res<()> {
    nc_modify_ring(m, move |x| {
        Ring::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(x.into_obj()))
    });
    Ok(())
}

/// `getTermNonCommRingId? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getTermNonCommRingId?", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_term_non_comm_ring_id_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_nc_ring_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `setTermNonCommRingId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setTermNonCommRingId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn set_term_non_comm_ring_id(m: &mut NonCommRingM<'_>, e: Expr) -> Res<()> {
    let id = m.ctx().ring_id().clone();
    if let Some(id2) = get_term_non_comm_ring_id_q(m.inner_mut(), &e)?
        .get()
        .cloned()
    {
        if id2 != id {
            report_issue(
                m.inner_mut(),
                m!("expression in two different rings", indent_expr(&e)),
            )?;
        }
        return Ok(());
    }
    modify_with(m.inner_mut(), move |s| {
        let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_nc_ring_id())
            .clone()
            .insert(ExprPtr::mk(e), id);
        s.with_expr_to_nc_ring_id(map.into_obj())
    });
    Ok(())
}

/// `NonCommSemiringM.getSemiring`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM.getSemiring", boxed)]
pub fn nc_get_semiring(m: &mut NonCommSemiringM<'_>) -> Res<Semiring> {
    let s = get_prime(m.inner_mut())?;
    let i = m.ctx().semiring_id().to_small().unwrap_or(usize::MAX);
    match s.nc_semirings().get(i) {
        Some(r) => Ok(r.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, invalid semiringId"),
        ),
    }
}

/// `NonCommSemiringM.modifySemiring f`.
pub fn nc_modify_semiring(m: &mut NonCommSemiringM<'_>, f: impl FnOnce(Semiring) -> Semiring) {
    let id = m.ctx().semiring_id().clone();
    modify_with(m.inner_mut(), move |s| {
        let a = s.nc_semirings().clone();
        let s = s.with_nc_semirings(LArray::new());
        s.with_nc_semirings(arr_modify(a, &id, f))
    });
}

/// `NonCommSemiringM.modifySemiring`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM.modifySemiring", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_nc_modify_semiring(m: &mut NonCommSemiringM<'_>, f: lean_obj::Obj) -> Res<()> {
    nc_modify_semiring(m, move |x| {
        Semiring::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(x.into_obj()))
    });
    Ok(())
}

/// `getTermNonCommSemiringId? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getTermNonCommSemiringId?", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_term_non_comm_semiring_id_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_nc_semiring_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `setTermNonCommSemiringId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setTermNonCommSemiringId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn set_term_non_comm_semiring_id(m: &mut NonCommSemiringM<'_>, e: Expr) -> Res<()> {
    let id = m.ctx().semiring_id().clone();
    if let Some(id2) = get_term_non_comm_semiring_id_q(m.inner_mut(), &e)?
        .get()
        .cloned()
    {
        if id2 != id {
            report_issue(
                m.inner_mut(),
                m!("expression in two different semirings", indent_expr(&e)),
            )?;
        }
        return Ok(());
    }
    modify_with(m.inner_mut(), move |s| {
        let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_nc_semiring_id())
            .clone()
            .insert(ExprPtr::mk(e), id);
        s.with_expr_to_nc_semiring_id(map.into_obj())
    });
    Ok(())
}
