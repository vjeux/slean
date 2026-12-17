//! Ports of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommRingM.lean` and
//! `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommSemiringM.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0), in part:
//! the non-commutative (semi)rings' records and solver states, and the (semi)ring of each term.
//! The type-class instances stay Lean's.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::ring_m::{get_prime, modify_with};
use super::types::{
    CompatRingState as RingState, CompatSemiringState as SemiringState,
    state_get_nc_ring as get_nc_ring, state_get_nc_semiring as get_nc_semiring,
};
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, report_issue, sym, throw_error};
use crate::m;
use lean_containers::PersistentHashMapExt;
use lean_obj::{Nat, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::{Ring, Semiring};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::{GoalM, NonCommRingM, NonCommSemiringM};
use lean_types::prelude::*;

/// `NonCommRingM.getRing`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommRingM.getRing", boxed)]
pub fn nc_get_ring(m: &mut NonCommRingM<'_>) -> Res<Ring> {
    let s = crate::sym::arith::types::get_arith_state(sym(m.inner_mut()))?;
    let i = m.ctx().ring_id().to_small().unwrap_or(usize::MAX);
    match s.nc_rings().get(i) {
        Some(r) => Ok(r.clone()),
        None => throw_error(m.inner_mut(), m!("`grind` internal error, invalid ringId")),
    }
}

/// `NonCommRingM.getRingState`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommRingM.getRingState", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn nc_get_ring_state(m: &mut NonCommRingM<'_>) -> Res<RingState> {
    let s = get_prime(m.inner_mut())?;
    Ok(crate::grind::arith::comm_ring::types::state_get_nc_ring(
        &s,
        m.ctx().ring_id(),
    ))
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
    let s = crate::sym::arith::types::get_arith_state(sym(m.inner_mut()))?;
    let i = m.ctx().semiring_id().to_small().unwrap_or(usize::MAX);
    match s.nc_semirings().get(i) {
        Some(r) => Ok(r.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, invalid semiringId"),
        ),
    }
}

/// `NonCommSemiringM.getSemiringState`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM.getSemiringState", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn nc_get_semiring_state(m: &mut NonCommSemiringM<'_>) -> Res<SemiringState> {
    let s = get_prime(m.inner_mut())?;
    Ok(crate::grind::arith::comm_ring::types::state_get_nc_semiring(&s, m.ctx().semiring_id()))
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

fn arr_modify<T: lean_obj::Value + Clone>(
    a: &lean_obj::LArray<T>,
    i: usize,
    f: impl FnOnce(T) -> T,
) -> lean_obj::LArray<T> {
    let mut v: Vec<T> = a.iter().cloned().collect();
    if let Some(x) = v.get_mut(i) {
        *x = f(x.clone());
    }
    lean_obj::LArray::from_vec(v)
}

/// `NonCommRingM.modifyRing f`: the non-commutative ring's record in the arithmetic state updated.
pub fn nc_modify_ring(m: &mut NonCommRingM<'_>, f: impl FnOnce(Ring) -> Ring) {
    use lean_types::lean::meta::sym::arith::types::StateApi as ArithStateApi;
    let i = m.ctx().ring_id().to_small().unwrap_or(usize::MAX);
    crate::sym::arith::types::modify_arith_state(
        crate::grind::handles::sym(m.inner_mut()),
        move |s| {
            let a = arr_modify(s.nc_rings(), i, f);
            s.with_nc_rings(a)
        },
    );
}

/// `NonCommSemiringM.modifySemiring f`: the non-commutative semiring's record updated.
pub fn nc_modify_semiring(m: &mut NonCommSemiringM<'_>, f: impl FnOnce(Semiring) -> Semiring) {
    use lean_types::lean::meta::sym::arith::types::StateApi as ArithStateApi;
    let i = m.ctx().semiring_id().to_small().unwrap_or(usize::MAX);
    crate::sym::arith::types::modify_arith_state(
        crate::grind::handles::sym(m.inner_mut()),
        move |s| {
            let a = arr_modify(s.nc_semirings(), i, f);
            s.with_nc_semirings(a)
        },
    );
}

/// `NonCommRingM.modifyRing`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommRingM.modifyRing", boxed, red_arg(x0, x1 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_nc_modify_ring(m: &mut NonCommRingM<'_>, f: lean_obj::Obj) -> Res<()> {
    nc_modify_ring(m, move |x| {
        Ring::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(x.into_obj()))
    });
    Ok(())
}

/// `NonCommSemiringM.modifySemiring`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM.modifySemiring", boxed, red_arg(x0, x1 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_nc_modify_semiring(m: &mut NonCommSemiringM<'_>, f: lean_obj::Obj) -> Res<()> {
    nc_modify_semiring(m, move |x| {
        Semiring::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(x.into_obj()))
    });
    Ok(())
}

/// `NonCommRingM.modifyRingState`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommRingM.modifyRingState", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_nc_modify_ring_state(m: &mut NonCommRingM<'_>, f: lean_obj::Obj) -> Res<()> {
    crate::grind::arith::comm_ring::types::modify_nc_ring_state(m, move |s| {
        RingState::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(s.into_obj()))
    });
    Ok(())
}

/// `NonCommSemiringM.modifySemiringState`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM.modifySemiringState", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_nc_modify_semiring_state(m: &mut NonCommSemiringM<'_>, f: lean_obj::Obj) -> Res<()> {
    crate::grind::arith::comm_ring::types::modify_nc_semiring_state(m, move |s| {
        SemiringState::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(s.into_obj()))
    });
    Ok(())
}
