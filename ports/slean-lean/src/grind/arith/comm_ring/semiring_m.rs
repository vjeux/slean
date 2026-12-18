//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SemiringM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): `SemiringM`'s semiring record and the record of
//! its ring envelope (`SemiringM.getCommSemiring`, `SemiringM.getCommRing`, …), the semiring's
//! cached `toQ` function and `AddRightCancel` instance, the semiring of each term
//! (`getTermSemiringId?`, `setTermSemiringId`), `mkSVar`, and `Expr.denoteAsRingExpr`. The
//! primed getters (`getAddFn'`, …) are `functions`', the generic `mkSVarCore` `arith_insts`'.
//!
//! Safe code over lean-types handles; entries from export!.

use super::arith_insts::{RingOps, SemiringArith, vars_get_bang};
use super::ring_m::{arr_modify, get_prime, modify_with};
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, report_issue, throw_error};
use crate::m;
use crate::name;
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRing, CommSemiring, CommSemiringApi as _, SemiringApi as _,
};
use lean_types::monad::{GoalM, SemiringM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

name! {
    TO_Q = "Lean.Grind.Ring.OfSemiring.toQ",
    ADD = "Add",
    ADD_RIGHT_CANCEL = "Lean.Grind.AddRightCancel",
}

/// `getSemiringId`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getSemiringId", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_semiring_id(m: &mut SemiringM<'_>) -> Res<Nat> {
    Ok(m.ctx().semiring_id().clone())
}

/// `SemiringM.getCommSemiring`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.getCommSemiring", boxed)]
pub fn get_comm_semiring(m: &mut SemiringM<'_>) -> Res<CommSemiring> {
    let s = get_prime(m.inner_mut())?;
    let i = m.ctx().semiring_id().to_small().unwrap_or(usize::MAX);
    match s.semirings().get(i) {
        Some(r) => Ok(r.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, invalid semiringId"),
        ),
    }
}

/// `SemiringM.modifyCommSemiring f`.
pub fn modify_comm_semiring(
    m: &mut SemiringM<'_>,
    f: impl FnOnce(CommSemiring) -> CommSemiring,
) -> Res<()> {
    let id = get_semiring_id(m)?;
    modify_with(m.inner_mut(), move |s| {
        let a = s.semirings().clone();
        let s = s.with_semirings(LArray::new());
        s.with_semirings(arr_modify(a, &id, f))
    });
    Ok(())
}

/// `SemiringM.modifyCommSemiring`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.modifyCommSemiring", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_modify_comm_semiring(m: &mut SemiringM<'_>, f: lean_obj::Obj) -> Res<()> {
    modify_comm_semiring(m, move |x| {
        CommSemiring::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(x.into_obj()))
    })
}

/// `SemiringM.getCommRing`: the record of the semiring's ring envelope.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.getCommRing", boxed)]
pub fn get_comm_ring(m: &mut SemiringM<'_>) -> Res<CommRing> {
    let s = get_prime(m.inner_mut())?;
    let ring_id = get_comm_semiring(m)?.ring_id().clone();
    match ring_id.to_small().and_then(|i| s.rings().get(i)) {
        Some(r) => Ok(r.clone()),
        None => throw_error(m.inner_mut(), m!("`grind` internal error, invalid ringId")),
    }
}

/// `SemiringM.modifyCommRing f`: the record of the semiring's ring envelope updated.
pub fn modify_comm_ring(m: &mut SemiringM<'_>, f: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
    let ring_id = get_comm_semiring(m)?.ring_id().clone();
    modify_with(m.inner_mut(), move |s| {
        let a = s.rings().clone();
        let s = s.with_rings(LArray::new());
        s.with_rings(arr_modify(a, &ring_id, f))
    });
    Ok(())
}

/// `SemiringM.modifyCommRing`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.SemiringM.modifyCommRing", boxed)]
pub fn entry_modify_comm_ring(m: &mut SemiringM<'_>, f: lean_obj::Obj) -> Res<()> {
    modify_comm_ring(m, move |x| {
        CommRing::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(x.into_obj()))
    })
}

/// `getToQFn`: the semiring's `OfSemiring.toQ`, canonicalized and cached.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getToQFn", boxed)]
pub fn get_to_q_fn(m: &mut SemiringM<'_>) -> Res<Expr> {
    let s = get_comm_semiring(m)?;
    if let Some(f) = s.to_q_fn_q().get() {
        return Ok(f.clone());
    }
    let sr = s.to_semiring();
    let e = Expr::app(
        Expr::app(
            Expr::r#const(
                TO_Q.get().clone(),
                lean_types::List::from_vec(vec![sr.u().clone()]),
            ),
            sr.r#type().clone(),
        ),
        sr.semiring_inst().clone(),
    );
    let f = SemiringArith(m).canon_expr(e)?;
    let f2 = f.clone();
    modify_comm_semiring(m, move |s| s.with_to_q_fn_q(LOption::some(f2)))?;
    Ok(f)
}

/// `mkAddRightCancelInst? u type` (private): the `AddRightCancel` instance of `type`'s
/// synthesized `Add`.
fn mk_add_right_cancel_inst_q(g: &mut GoalM<'_>, u: &Level, ty: &Expr) -> Res<Option<Expr>> {
    let us = || lean_types::List::from_vec(vec![u.clone()]);
    let add = Expr::app(Expr::r#const(ADD.get().clone(), us()), ty.clone());
    let Some(add_inst) = super::arith_insts::goal_synth_instance_q(g, add)? else {
        return Ok(None);
    };
    let add_right_cancel = Expr::app(
        Expr::app(
            Expr::r#const(ADD_RIGHT_CANCEL.get().clone(), us()),
            ty.clone(),
        ),
        add_inst,
    );
    super::arith_insts::goal_synth_instance_q(g, add_right_cancel)
}

/// `getAddRightCancelInst?`: the semiring's `AddRightCancel` instance, cached (failures too).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getAddRightCancelInst?", boxed)]
pub fn get_add_right_cancel_inst_q(m: &mut SemiringM<'_>) -> Res<LOption<Expr>> {
    let s = get_comm_semiring(m)?;
    if let Some(r) = s.add_right_cancel_inst_q().get() {
        return Ok(r.clone());
    }
    let sr = s.to_semiring();
    let r = LOption::from_option(mk_add_right_cancel_inst_q(
        m.inner_mut(),
        sr.u(),
        sr.r#type(),
    )?);
    let r2 = r.clone();
    modify_comm_semiring(m, move |s| {
        s.with_add_right_cancel_inst_q(LOption::some(r2))
    })?;
    Ok(r)
}

/// `getTermSemiringId? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getTermSemiringId?", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_term_semiring_id_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_semiring_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `setTermSemiringId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setTermSemiringId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn set_term_semiring_id(m: &mut SemiringM<'_>, e: Expr) -> Res<()> {
    let id = get_semiring_id(m)?;
    if let Some(id2) = get_term_semiring_id_q(m.inner_mut(), &e)?.get().cloned() {
        if id2 != id {
            report_issue(
                m.inner_mut(),
                m!("expression in two different semirings", indent_expr(&e)),
            )?;
        }
        return Ok(());
    }
    modify_with(m.inner_mut(), move |s| {
        let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_semiring_id())
            .clone()
            .insert(ExprPtr::mk(e), id);
        s.with_expr_to_semiring_id(map.into_obj())
    });
    Ok(())
}

/// `mkSVar e`: `mkSVarCore e` at `SemiringM`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkSVar", boxed)]
pub fn mk_s_var(m: &mut SemiringM<'_>, e: Expr) -> Res<Nat> {
    super::arith_insts::mk_s_var_core(&mut SemiringArith(m), &e)
}

/// `Expr.denoteAsRingExpr.go e` (private): the semiring expression as a term of its ring envelope
/// (`toQ` on variables).
fn denote_as_ring_expr_go(m: &mut SemiringM<'_>, e: &RingExpr) -> Res<Expr> {
    use lean_types::init::grind::ring::comm_solver::ExprView as RExpr;
    match e.view() {
        RExpr::Num { k } => super::denote_expr::denote_num(&mut SemiringArith(m), k),
        RExpr::NatCast { k } => {
            super::denote_expr::denote_num(&mut SemiringArith(m), &lean_obj::Int::of_nat(k))
        }
        RExpr::Var { i } => {
            let to_q = get_to_q_fn(m)?;
            let s = SemiringArith(m).get_semiring()?;
            let v = vars_get_bang(PersistentArray::<Expr>::cast_ref(s.vars()), i);
            Ok(Expr::app(to_q, v))
        }
        RExpr::Add { a, b } => {
            let f = super::functions::get_add_fn(&mut SemiringArith(m))?;
            let a = denote_as_ring_expr_go(m, a)?;
            let b = denote_as_ring_expr_go(m, b)?;
            Ok(Expr::app(Expr::app(f, a), b))
        }
        RExpr::Mul { a, b } => {
            let f = super::functions::get_mul_fn(&mut SemiringArith(m))?;
            let a = denote_as_ring_expr_go(m, a)?;
            let b = denote_as_ring_expr_go(m, b)?;
            Ok(Expr::app(Expr::app(f, a), b))
        }
        RExpr::Pow { a, k } => {
            let f = super::functions::get_pow_fn(&mut SemiringArith(m))?;
            let a = denote_as_ring_expr_go(m, a)?;
            Ok(Expr::app(
                Expr::app(f, a),
                crate::data::vocab::expr::mk_nat_lit(k.clone()),
            ))
        }
        _ => crate::grind::handles::panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM.0.Lean.Grind.CommRing.Expr.denoteAsRingExpr.go Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM:159:39: unreachable code has been reached",
        ),
    }
}

/// `CommRing.Expr.denoteAsRingExpr e`: [`denote_as_ring_expr_go`], maximally shared.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.denoteAsRingExpr", boxed)]
pub fn expr_denote_as_ring_expr(m: &mut SemiringM<'_>, e: RingExpr) -> Res<Expr> {
    let r = denote_as_ring_expr_go(m, &e)?;
    crate::sym::sym_m::share_common(crate::grind::handles::sym(m.inner_mut()), r)
}

/// `Expr.denoteAsRingExpr.go`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM.0.Lean.Grind.CommRing.Expr.denoteAsRingExpr.go",
    boxed
)]
pub fn entry_denote_as_ring_expr_go(m: &mut SemiringM<'_>, e: RingExpr) -> Res<Expr> {
    denote_as_ring_expr_go(m, &e)
}
