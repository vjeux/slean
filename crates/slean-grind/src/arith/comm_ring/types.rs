//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Types.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the order of the ring solver's equations, the
//! polynomial of a derivation, and the per-goal states of each (semi)ring id. The structures,
//! their derived instances, `ringExt` and the `@[inline]` updates taking closures (`modify'`,
//! `State.modifyRing`, …) stay Lean's for compiled callers; their Rust forms here serve the
//! ports (`get'` is ring_m's `get_prime`).
//!
//! `RingM.run`, `RingM.modifyCommRingState` and `withCheckCoeffDvd` (abbreviations of RingM.lean
//! and SemiringM.lean without compiled symbols of their own) are written here at their monads.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::ring_m::modify_with;
use crate::handles::Res;
use lean_calls::lean::meta::tactic::grind::arith::comm_ring::types as lt;
use lean_obj::monad::{MonadHandle, ReaderLayer};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::grind::ring::comm_solver::Poly;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::non_comm_ring_m::Context as NonCommRingContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::non_comm_semiring_m::Context as NonCommSemiringContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::semiring_m::Context as SemiringContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingState, EqCnstr, PolyDerivation, PolyDerivationView, RingState, SemiringState, State,
};
use lean_types::monad::{GoalM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use slean_sym::arith::poly::poly_degree;
use std::cmp::Ordering;

/// `EqCnstr.compare c₁ c₂`: by sugar, then by the polynomial's degree, then by id.
pub fn eq_cnstr_compare(c1: &EqCnstr, c2: &EqCnstr) -> Ordering {
    c1.sugar()
        .cmp(c2.sugar())
        .then_with(|| poly_degree(c1.p()).cmp(&poly_degree(c2.p())))
        .then_with(|| c1.id().cmp(c2.id()))
}

/// The export of `EqCnstr.compare` (`Ordering` as its constructor index).
pub fn entry_eq_cnstr_compare(c1: &EqCnstr, c2: &EqCnstr) -> u8 {
    match eq_cnstr_compare(c1, c2) {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// `PolyDerivation.p d`: the polynomial the derivation ends with.
pub fn poly_derivation_p(d: &PolyDerivation) -> Poly {
    match d.view() {
        PolyDerivationView::Input { p } => p.clone(),
        PolyDerivationView::Step { p, .. } => p.clone(),
        PolyDerivationView::NormEq0 { p, .. } => p.clone(),
        _ => unreachable!(),
    }
}

/// `s.getD i {}` for a per-goal state array: the entry, or `dflt` beyond the array.
fn get_d<T: Value>(a: &LArray<T>, i: &Nat, dflt: &T) -> T {
    match i.to_small().and_then(|i| a.get(i)) {
        Some(x) => x.clone(),
        None => dflt.clone(),
    }
}

/// `State.getRing s ringId`: the commutative ring's solver state, empty if unused.
pub fn state_get_ring(s: &State, ring_id: &Nat) -> CommRingState {
    get_d(
        s.rings(),
        ring_id,
        lt::INST_INHABITED_COMM_RING_STATE_DEFAULT.get(),
    )
}

/// `State.getSemiring s semiringId`.
pub fn state_get_semiring(s: &State, semiring_id: &Nat) -> SemiringState {
    get_d(
        s.semirings(),
        semiring_id,
        lt::INST_INHABITED_SEMIRING_STATE_DEFAULT.get(),
    )
}

/// `State.getNCRing s ringId`.
pub fn state_get_nc_ring(s: &State, ring_id: &Nat) -> RingState {
    get_d(
        s.nc_rings(),
        ring_id,
        lt::INST_INHABITED_RING_STATE_DEFAULT.get(),
    )
}

/// `State.getNCSemiring s semiringId`.
pub fn state_get_nc_semiring(s: &State, semiring_id: &Nat) -> SemiringState {
    get_d(
        s.nc_semirings(),
        semiring_id,
        lt::INST_INHABITED_SEMIRING_STATE_DEFAULT.get(),
    )
}

/// `padAndModify a i f` (private): `(a.rightpad (i + 1) default).modify i f`, in place when the
/// array is exclusive.
fn pad_and_modify<T: Value>(a: LArray<T>, i: &Nat, dflt: &T, f: impl FnOnce(T) -> T) -> LArray<T> {
    let Some(i) = i.to_small() else {
        return a;
    };
    let mut a = a;
    {
        let mut m = a.make_mut();
        while m.len() < i + 1 {
            m.push(dflt.clone());
        }
        let x = m.take(i);
        m.set(i, f(x));
    }
    a
}

/// `State.modifyRing s ringId f`.
pub fn state_modify_ring(
    s: State,
    ring_id: &Nat,
    f: impl FnOnce(CommRingState) -> CommRingState,
) -> State {
    let rings = s.rings().clone();
    let s = s.with_rings(LArray::new());
    let rings = pad_and_modify(
        rings,
        ring_id,
        lt::INST_INHABITED_COMM_RING_STATE_DEFAULT.get(),
        f,
    );
    s.with_rings(rings)
}

/// `State.modifySemiring s semiringId f`.
pub fn state_modify_semiring(
    s: State,
    semiring_id: &Nat,
    f: impl FnOnce(SemiringState) -> SemiringState,
) -> State {
    let a = s.semirings().clone();
    let s = s.with_semirings(LArray::new());
    let a = pad_and_modify(
        a,
        semiring_id,
        lt::INST_INHABITED_SEMIRING_STATE_DEFAULT.get(),
        f,
    );
    s.with_semirings(a)
}

/// `State.modifyNCRing s ringId f`.
pub fn state_modify_nc_ring(
    s: State,
    ring_id: &Nat,
    f: impl FnOnce(RingState) -> RingState,
) -> State {
    let a = s.nc_rings().clone();
    let s = s.with_nc_rings(LArray::new());
    let a = pad_and_modify(a, ring_id, lt::INST_INHABITED_RING_STATE_DEFAULT.get(), f);
    s.with_nc_rings(a)
}

/// `State.modifyNCSemiring s semiringId f`.
pub fn state_modify_nc_semiring(
    s: State,
    semiring_id: &Nat,
    f: impl FnOnce(SemiringState) -> SemiringState,
) -> State {
    let a = s.nc_semirings().clone();
    let s = s.with_nc_semirings(LArray::new());
    let a = pad_and_modify(
        a,
        semiring_id,
        lt::INST_INHABITED_SEMIRING_STATE_DEFAULT.get(),
        f,
    );
    s.with_nc_semirings(a)
}

/// `RingM.run ringId x` (RingM.lean): `x` with the ring id, `checkCoeffDvd := false`.
pub fn ring_m_run<R>(
    g: &mut GoalM<'_>,
    ring_id: Nat,
    x: impl FnOnce(&mut RingM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = RingContext::mk(ring_id, false);
    let mut m = ReaderLayer::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `SemiringM.run semiringId x` (SemiringM.lean).
pub fn semiring_m_run<R>(
    g: &mut GoalM<'_>,
    semiring_id: Nat,
    x: impl FnOnce(&mut SemiringM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = SemiringContext::mk(semiring_id);
    let mut m = ReaderLayer::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `NonCommRingM.run ringId x` (NonCommRingM.lean).
pub fn non_comm_ring_m_run<R>(
    g: &mut GoalM<'_>,
    ring_id: Nat,
    x: impl FnOnce(&mut NonCommRingM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = NonCommRingContext::mk(ring_id);
    let mut m = ReaderLayer::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `NonCommSemiringM.run semiringId x` (NonCommSemiringM.lean).
pub fn non_comm_semiring_m_run<R>(
    g: &mut GoalM<'_>,
    semiring_id: Nat,
    x: impl FnOnce(&mut NonCommSemiringM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = NonCommSemiringContext::mk(semiring_id);
    let mut m = ReaderLayer::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `withCheckCoeffDvd x` (RingM.lean): `x` with `checkCoeffDvd := true`.
pub fn with_check_coeff_dvd<R>(
    m: &mut RingM<'_>,
    x: impl FnOnce(&mut RingM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = m.ctx().clone().with_check_coeff_dvd(true);
    m.with_ctx(&ctx, |m| x(m))
}

/// `RingM.modifyCommRingState f` (RingM.lean): `modify' fun s => s.modifyRing ringId f`.
pub fn modify_comm_ring_state(m: &mut RingM<'_>, f: impl FnOnce(CommRingState) -> CommRingState) {
    let ring_id = m.ctx().ring_id().clone();
    modify_with(m.inner_mut(), |s| state_modify_ring(s, &ring_id, f));
}

/// `SemiringM.modifySemiringState f` (SemiringM.lean).
pub fn modify_semiring_state(
    m: &mut SemiringM<'_>,
    f: impl FnOnce(SemiringState) -> SemiringState,
) {
    let id = m.ctx().semiring_id().clone();
    modify_with(m.inner_mut(), |s| state_modify_semiring(s, &id, f));
}

/// `NonCommRingM.modifyRingState f` (NonCommRingM.lean).
pub fn modify_nc_ring_state(m: &mut NonCommRingM<'_>, f: impl FnOnce(RingState) -> RingState) {
    let id = m.ctx().ring_id().clone();
    modify_with(m.inner_mut(), |s| state_modify_nc_ring(s, &id, f));
}

/// `NonCommSemiringM.modifySemiringState f` (NonCommSemiringM.lean).
pub fn modify_nc_semiring_state(
    m: &mut NonCommSemiringM<'_>,
    f: impl FnOnce(SemiringState) -> SemiringState,
) {
    let id = m.ctx().semiring_id().clone();
    modify_with(m.inner_mut(), |s| state_modify_nc_semiring(s, &id, f));
}

fn apply_state_fn<T: Value>(f: &lean_obj::Obj, x: T) -> T {
    T::from_obj(lean_obj::closure::Closure::cast_ref(f).apply1(x.into_obj()))
}

/// `State.modifyRing`'s C entry signature (`f` a Lean function).
pub fn entry_state_modify_ring(s: State, ring_id: &Nat, f: lean_obj::Obj) -> State {
    state_modify_ring(s, ring_id, |x| apply_state_fn(&f, x))
}

/// `State.modifySemiring`'s C entry signature (`f` a Lean function).
pub fn entry_state_modify_semiring(s: State, semiring_id: &Nat, f: lean_obj::Obj) -> State {
    state_modify_semiring(s, semiring_id, |x| apply_state_fn(&f, x))
}

/// `State.modifyNCRing`'s C entry signature (`f` a Lean function).
pub fn entry_state_modify_nc_ring(s: State, ring_id: &Nat, f: lean_obj::Obj) -> State {
    state_modify_nc_ring(s, ring_id, |x| apply_state_fn(&f, x))
}

/// `State.modifyNCSemiring`'s C entry signature (`f` a Lean function).
pub fn entry_state_modify_nc_semiring(s: State, semiring_id: &Nat, f: lean_obj::Obj) -> State {
    state_modify_nc_semiring(s, semiring_id, |x| apply_state_fn(&f, x))
}

fn call_x<M: lean_obj::monad::MonadHandle>(m: &mut M, x: &lean_obj::Obj) -> Res<lean_obj::Obj> {
    lean_obj::closure::Closure::cast_ref(x)
        .call(m, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `RingM.run`'s C entry signature (`x` a Lean `RingM α`).
pub fn entry_ring_m_run(g: &mut GoalM<'_>, ring_id: Nat, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    ring_m_run(g, ring_id, |m| call_x(m, &x))
}

/// `SemiringM.run`'s C entry signature (`x` a Lean `SemiringM α`).
pub fn entry_semiring_m_run(
    g: &mut GoalM<'_>,
    semiring_id: Nat,
    x: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    semiring_m_run(g, semiring_id, |m| call_x(m, &x))
}

/// `NonCommRingM.run`'s C entry signature (`x` a Lean `NonCommRingM α`).
pub fn entry_non_comm_ring_m_run(
    g: &mut GoalM<'_>,
    ring_id: Nat,
    x: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    non_comm_ring_m_run(g, ring_id, |m| call_x(m, &x))
}

/// `NonCommSemiringM.run`'s C entry signature (`x` a Lean `NonCommSemiringM α`).
pub fn entry_non_comm_semiring_m_run(
    g: &mut GoalM<'_>,
    semiring_id: Nat,
    x: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    non_comm_semiring_m_run(g, semiring_id, |m| call_x(m, &x))
}

/// `modify' f` (`CommRing/Types.lean`): the ring extension's state updated by a Lean function.
pub fn entry_modify_prime(g: &mut GoalM<'_>, f: lean_obj::Obj) -> Res<()> {
    modify_with(g, |s| apply_state_fn(&f, s));
    Ok(())
}

/// `withCheckCoeffDvd`'s C entry signature (`x` a Lean `RingM α`).
pub fn entry_with_check_coeff_dvd(m: &mut RingM<'_>, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    with_check_coeff_dvd(m, |m| call_x(m, &x))
}

/// `withCheckingNumEq0 k` (`CommRing/EqCnstr.lean`): `k`, then `checkNumEq0Updated` in a `finally`.
pub fn entry_with_checking_num_eq0(m: &mut RingM<'_>, k: lean_obj::Obj) -> Res<()> {
    let r = call_x(m, &k);
    crate::arith::comm_ring::eq_cnstr::check_num_eq0_updated(m)?;
    r.map(|_| ())
}
