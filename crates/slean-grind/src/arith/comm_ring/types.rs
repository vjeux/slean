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
use lean_obj::monad::{MonadHandle, ReaderLayer};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::grind::ring::comm_solver::Poly;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::non_comm_ring_m::Context as NonCommRingContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::non_comm_semiring_m::Context as NonCommSemiringContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::semiring_m::Context as SemiringContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    EqCnstr, PolyDerivation, PolyDerivationView, State,
};
slean_version::if_ge_4_36! {
    pub use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
        CommRingState as CompatCommRingState, CommRingStateApi as CompatCommRingStateApi,
        RingState as CompatRingState, RingStateApi as CompatRingStateApi,
        SemiringState as CompatSemiringState, SemiringStateApi as CompatSemiringStateApi,
        SemiringState as CompatCommSemiringState,
    };
}
slean_version::if_lt_4_36! {
    pub use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
        CommRing as CompatCommRingState, CommRingApi as CompatCommRingStateApi,
        CommSemiring as CompatCommSemiringState,
        Ring as CompatRingState, RingApi as CompatRingStateApi,
        Semiring as CompatSemiringState, SemiringApi as CompatSemiringStateApi,
    };
}
type CommRingState = CompatCommRingState;
type RingState = CompatRingState;
type SemiringState = CompatSemiringState;
type CommSemiringState = CompatCommSemiringState;

pub fn comm_ring_state_to_ring(s: &CompatCommRingState) -> &CompatRingState {
    slean_version::if_else_ge_4_36!({ s.to_ring_state() } else { s.to_ring() })
}

pub fn comm_ring_state_with_to_ring(
    s: CompatCommRingState,
    r: CompatRingState,
) -> CompatCommRingState {
    slean_version::if_else_ge_4_36!({ s.with_to_ring_state(r) } else { s.with_to_ring(r) })
}

pub fn comm_ring_state_vars(s: &CompatCommRingState) -> &lean_obj::Obj {
    comm_ring_state_to_ring(s).vars()
}

pub fn comm_semiring_state_vars(s: &CompatCommSemiringState) -> &lean_obj::Obj {
    slean_version::if_else_ge_4_36!({ s.vars() } else { s.to_semiring().vars() })
}

pub fn comm_semiring_state_var_map(s: &CompatCommSemiringState) -> &lean_obj::Obj {
    slean_version::if_else_ge_4_36!({ s.var_map() } else { s.to_semiring().var_map() })
}

pub fn comm_semiring_state_to_semiring(s: &CompatCommSemiringState) -> &CompatSemiringState {
    slean_version::if_else_ge_4_36!({ s } else { s.to_semiring() })
}

pub fn comm_semiring_state_denote(s: &CompatCommSemiringState) -> &lean_obj::Obj {
    comm_semiring_state_to_semiring(s).denote()
}

pub fn comm_semiring_state_with_denote(
    s: CompatCommSemiringState,
    d: lean_obj::Obj,
) -> CompatCommSemiringState {
    slean_version::if_else_ge_4_36!({
        s.with_denote(d)
    } else {
        {
            let sr = s.to_semiring().clone().with_denote(d);
            s.with_to_semiring(sr)
        }
    })
}

pub fn comm_semiring_state_with_vars_and_map(
    s: CompatCommSemiringState,
    v: lean_obj::Obj,
    m: lean_obj::Obj,
) -> CompatCommSemiringState {
    slean_version::if_else_ge_4_36!({
        s.with_vars(v).with_var_map(m)
    } else {
        {
            let sr = s.to_semiring().clone().with_vars(v).with_var_map(m);
            s.with_to_semiring(sr)
        }
    })
}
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
    let dflt = defaults::inst_inhabited_comm_ring_state_default();
    get_d(s.rings(), ring_id, &dflt)
}

/// `State.getSemiring s semiringId`.
pub fn state_get_semiring(s: &State, semiring_id: &Nat) -> CommSemiringState {
    let dflt = defaults::inst_inhabited_comm_semiring_state_default();
    get_d(s.semirings(), semiring_id, &dflt)
}

/// `State.getNCRing s ringId`.
pub fn state_get_nc_ring(s: &State, ring_id: &Nat) -> RingState {
    let dflt = defaults::inst_inhabited_ring_state_default();
    get_d(s.nc_rings(), ring_id, &dflt)
}

/// `State.getNCSemiring s semiringId`.
pub fn state_get_nc_semiring(s: &State, semiring_id: &Nat) -> SemiringState {
    let dflt = defaults::inst_inhabited_semiring_state_default();
    get_d(s.nc_semirings(), semiring_id, &dflt)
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
    let dflt = defaults::inst_inhabited_comm_ring_state_default();
    let rings = pad_and_modify(rings, ring_id, &dflt, f);
    s.with_rings(rings)
}

/// `State.modifySemiring s semiringId f`.
pub fn state_modify_semiring(
    s: State,
    semiring_id: &Nat,
    f: impl FnOnce(CommSemiringState) -> CommSemiringState,
) -> State {
    let a = s.semirings().clone();
    let s = s.with_semirings(LArray::new());
    let dflt = defaults::inst_inhabited_comm_semiring_state_default();
    let a = pad_and_modify(a, semiring_id, &dflt, f);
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
    let dflt = defaults::inst_inhabited_ring_state_default();
    let a = pad_and_modify(a, ring_id, &dflt, f);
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
    let dflt = defaults::inst_inhabited_semiring_state_default();
    let a = pad_and_modify(a, semiring_id, &dflt, f);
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
    f: impl FnOnce(CommSemiringState) -> CommSemiringState,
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

/// The `Inhabited` instances' values (spec 002 FR16: built once per process, one object per
/// distinct closed term, as Lean's closed-term cache shares them).
pub mod defaults {
    use super::{
        CompatCommRingState as CommRingState, CompatCommRingStateApi as CommRingStateApi,
        CompatCommSemiringState as CommSemiringState, CompatRingState as RingState,
        CompatRingStateApi as RingStateApi, CompatSemiringState as SemiringState,
        CompatSemiringStateApi as SemiringStateApi,
    };
    use lean_containers::{
        PersistentArrayExt, PersistentHashMapExt, PersistentHashSetExt, TreeSetExt,
    };
    use lean_obj::{LArray, LeanLazy, Nat, Obj, Value};
    use lean_types::List;
    use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Poly};
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
        EqCnstr, EqCnstrApi, EqCnstrProof, EqCnstrProofApi, State, StateApi,
    };
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use lean_types::prelude::*;

    slean_sym::name! {
        INHABITED_EXPR_DUMMY = "_inhabitedExprDummy",
    }

    /// `default : Expr` (`mkConst `_inhabitedExprDummy`).
    static EXPR_DEFAULT: LeanLazy<Expr> =
        LeanLazy::new(|| Expr::r#const(INHABITED_EXPR_DUMMY.get().clone(), List::nil()));
    /// `.core default default default default`.
    static EQ_CNSTR_PROOF: LeanLazy<EqCnstrProof> = LeanLazy::new(|| {
        let e = EXPR_DEFAULT.get().clone();
        let re: RingExpr = slean_init::lean_globals::init::grind::ring::comm_solver::INST_INHABITED_EXPR_DEFAULT
            .get()
            .clone();
        EqCnstrProof::core(e.clone(), e, re.clone(), re)
    });
    /// `{ p := default, h := default, sugar := 0, id := 0 }`.
    static EQ_CNSTR: LeanLazy<EqCnstr> = LeanLazy::new(|| {
        let p: Poly = slean_init::lean_globals::init::grind::ring::comm_solver::INST_INHABITED_POLY_DEFAULT
            .get()
            .clone();
        EqCnstr::mk(
            p,
            EQ_CNSTR_PROOF.get().clone(),
            Nat::small(0),
            Nat::small(0),
        )
    });

    /// The empty `PHashMap` of `SemiringState`'s fields.
    static SEMIRING_MAP_EMPTY: LeanLazy<Obj> =
        LeanLazy::new(|| PersistentHashMap::<ExprPtr, Obj>::empty().into_obj());
    /// The empty `PHashMap` of `RingState`'s and `State`'s fields.
    static RING_MAP_EMPTY: LeanLazy<Obj> =
        LeanLazy::new(|| PersistentHashMap::<ExprPtr, Obj>::empty().into_obj());
    /// The empty `PArray` of the (semi)ring states' `vars`.
    static VARS_EMPTY: LeanLazy<Obj> =
        LeanLazy::new(|| PersistentArray::<Expr>::empty().into_obj());
    /// The empty `PArray` of `CommRingState`'s `denoteEntries` and `diseqs`.
    static COMM_RING_ARRAY_EMPTY: LeanLazy<Obj> =
        LeanLazy::new(|| PersistentArray::<Obj>::empty().into_obj());
    /// The empty `PHashSet` of `CommRingState.invSet`.
    static INV_SET_EMPTY: LeanLazy<Obj> =
        LeanLazy::new(|| PersistentHashSet::<ExprPtr>::empty().into_obj());
    /// `#[]`, `State`'s arrays.
    static ARRAY_EMPTY: LeanLazy<Obj> = LeanLazy::new(|| LArray::<Obj>::new().into_obj());

    static SEMIRING_STATE: LeanLazy<SemiringState> = LeanLazy::new(|| {
        let m = SEMIRING_MAP_EMPTY.get().clone();
        slean_version::if_else_ge_4_36!({
            SemiringState::mk(m.clone(), VARS_EMPTY.get().clone(), m)
        } else {
            {
                let e = EXPR_DEFAULT.get().clone();
                let u = lean_types::lean::level::Level::zero();
                SemiringState::mk(
                    Nat::small(0),
                    e.clone(),
                    u,
                    e,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    m.clone(),
                    VARS_EMPTY.get().clone(),
                    m,
                )
            }
        })
    });
    static COMM_SEMIRING_STATE: LeanLazy<CommSemiringState> = LeanLazy::new(|| {
        slean_version::if_else_ge_4_36!({
            SEMIRING_STATE.get().clone()
        } else {
            {
                use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::CommSemiringApi as _;
                CommSemiringState::mk(
                    SEMIRING_STATE.get().clone(),
                    Nat::small(0),
                    EXPR_DEFAULT.get().clone(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                )
            }
        })
    });
    static RING_STATE: LeanLazy<RingState> = LeanLazy::new(|| {
        let m = RING_MAP_EMPTY.get().clone();
        slean_version::if_else_ge_4_36!({
            // v4.37 added `natCastSet`, `natCasts` and `hasIntCast` (spec 036 FR4).
            slean_version::if_else_ge_4_37!({
                RingState::mk(
                    VARS_EMPTY.get().clone(),
                    m.clone(),
                    m,
                    lean_types::lean::data::persistent_hash_set::PersistentHashSet::<ExprPtr>::empty()
                        .into_obj(),
                    VARS_EMPTY.get().clone(),
                    false,
                )
            } else {
                RingState::mk(VARS_EMPTY.get().clone(), m.clone(), m)
            })
        } else {
            {
                let e = EXPR_DEFAULT.get().clone();
                let u = lean_types::lean::level::Level::zero();
                RingState::mk(
                    Nat::small(0),
                    e.clone(),
                    u,
                    e.clone(),
                    e,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    VARS_EMPTY.get().clone(),
                    m.clone(),
                    m,
                )
            }
        })
    });
    static COMM_RING_STATE: LeanLazy<CommRingState> = LeanLazy::new(|| {
        let a = COMM_RING_ARRAY_EMPTY.get().clone();
        slean_version::if_else_ge_4_36!({
            CommRingState::mk(
                RING_STATE.get().clone(),
                a.clone(),
                Nat::small(0),
                Nat::small(0),
                TreeSet::<EqCnstr>::empty(),
                List::nil(),
                a,
                false,
                INV_SET_EMPTY.get().clone(),
                Nat::small(0),
                lean_types::Option::none(),
                false,
            )
        } else {
            {
                let e = EXPR_DEFAULT.get().clone();
                CommRingState::mk(
                    RING_STATE.get().clone(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    e.clone(),
                    e,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    a.clone(),
                    Nat::small(0),
                    Nat::small(0),
                    TreeSet::<EqCnstr>::empty(),
                    List::nil(),
                    a,
                    false,
                    INV_SET_EMPTY.get().clone(),
                    Nat::small(0),
                    lean_types::Option::none(),
                    false,
                )
            }
        })
    });
    static STATE: LeanLazy<State> = LeanLazy::new(|| {
        let a = ARRAY_EMPTY.get().clone();
        let m = RING_MAP_EMPTY.get().clone();
        slean_version::if_else_ge_4_36!({
            State::mk(
                LArray::from_obj(a.clone()),
                m.clone(),
                LArray::from_obj(a.clone()),
                m.clone(),
                LArray::from_obj(a.clone()),
                m.clone(),
                LArray::from_obj(a),
                m,
                Nat::small(0),
                false,
            )
        } else {
            State::mk(
                LArray::from_obj(a.clone()),
                m.clone(),
                m.clone(),
                LArray::from_obj(a.clone()),
                m.clone(),
                m.clone(),
                LArray::from_obj(a.clone()),
                m.clone(),
                m.clone(),
                LArray::from_obj(a),
                m.clone(),
                m,
                Nat::small(0),
                false,
            )
        })
    });

    pub fn inst_inhabited_comm_semiring_state_default() -> CommSemiringState {
        COMM_SEMIRING_STATE.get().clone()
    }

    /// `instInhabitedEqCnstrProof` (an `Inhabited` instance is its `default`).
    pub fn inst_inhabited_eq_cnstr_proof() -> EqCnstrProof {
        EQ_CNSTR_PROOF.get().clone()
    }
    /// `instInhabitedEqCnstr`.
    pub fn inst_inhabited_eq_cnstr() -> EqCnstr {
        EQ_CNSTR.get().clone()
    }
    /// `instInhabitedSemiringState.default` (`deriving Inhabited`: every field `{}`).
    pub fn inst_inhabited_semiring_state_default() -> SemiringState {
        SEMIRING_STATE.get().clone()
    }
    /// `instInhabitedSemiringState`.
    pub fn inst_inhabited_semiring_state() -> SemiringState {
        SEMIRING_STATE.get().clone()
    }
    /// `instInhabitedRingState.default`.
    pub fn inst_inhabited_ring_state_default() -> RingState {
        RING_STATE.get().clone()
    }
    /// `instInhabitedRingState`.
    pub fn inst_inhabited_ring_state() -> RingState {
        RING_STATE.get().clone()
    }
    /// `instInhabitedCommRingState.default` (its `RingState` part is `RingState`'s default).
    pub fn inst_inhabited_comm_ring_state_default() -> CommRingState {
        COMM_RING_STATE.get().clone()
    }
    /// `instInhabitedCommRingState`.
    pub fn inst_inhabited_comm_ring_state() -> CommRingState {
        COMM_RING_STATE.get().clone()
    }
    /// `instInhabitedState.default`.
    pub fn inst_inhabited_state_default() -> State {
        STATE.get().clone()
    }
    /// `instInhabitedState`.
    pub fn inst_inhabited_state() -> State {
        STATE.get().clone()
    }
}

// v4.35's `Lean.Meta.Tactic.Grind.Arith.CommRing.Types` keeps each (semi)ring's classification
// (instances, cached operator functions, `one?`) in the solver's own records (`Ring`,
// `CommRing extends Ring`, `Semiring`, `CommSemiring extends Semiring`, together with the per-goal
// state), where v4.36 moved it to `Sym.Arith.State`. The ports read and update the classification
// as `Sym.Arith` records; on v4.35 these views make them from the solver's records and write their
// updates back, field for field (v4.35's `Sym.Arith` records have exactly these fields).
slean_version::if_lt_4_36! {
    use lean_types::lean::meta::sym::arith::types::{
        CommRing as SymCommRing, CommRingApi as SymCommRingApi,
        CommSemiring as SymCommSemiring, CommSemiringApi as SymCommSemiringApi, Ring as SymRing,
        RingApi as SymRingApi, Semiring as SymSemiring, SemiringApi as SymSemiringApi,
    };

    /// v4.35: a ring record's classification as a `Sym.Arith.Ring`.
    pub fn v435_ring_to_sym(r: &CompatRingState) -> SymRing {
        SymRing::mk(
            r.id().clone(),
            r.r#type().clone(),
            r.u().clone(),
            r.ring_inst().clone(),
            r.semiring_inst().clone(),
            r.char_inst_q().clone(),
            r.add_fn_q().clone(),
            r.mul_fn_q().clone(),
            r.sub_fn_q().clone(),
            r.neg_fn_q().clone(),
            r.pow_fn_q().clone(),
            r.int_cast_fn_q().clone(),
            r.nat_cast_fn_q().clone(),
            r.one_q().clone(),
        )
    }

    /// v4.35: a ring record with the classification `s` written back.
    pub fn v435_ring_with_sym(r: CompatRingState, s: &SymRing) -> CompatRingState {
        r.with_id(s.id().clone())
            .with_type(s.r#type().clone())
            .with_u(s.u().clone())
            .with_ring_inst(s.ring_inst().clone())
            .with_semiring_inst(s.semiring_inst().clone())
            .with_char_inst_q(s.char_inst_q().clone())
            .with_add_fn_q(s.add_fn_q().clone())
            .with_mul_fn_q(s.mul_fn_q().clone())
            .with_sub_fn_q(s.sub_fn_q().clone())
            .with_neg_fn_q(s.neg_fn_q().clone())
            .with_pow_fn_q(s.pow_fn_q().clone())
            .with_int_cast_fn_q(s.int_cast_fn_q().clone())
            .with_nat_cast_fn_q(s.nat_cast_fn_q().clone())
            .with_one_q(s.one_q().clone())
    }

    /// v4.35: a commutative ring record's classification as a `Sym.Arith.CommRing`.
    pub fn v435_comm_ring_to_sym(r: &CompatCommRingState) -> SymCommRing {
        SymCommRing::mk(
            v435_ring_to_sym(r.to_ring()),
            r.inv_fn_q().clone(),
            r.semiring_id_q().clone(),
            r.comm_semiring_inst().clone(),
            r.comm_ring_inst().clone(),
            r.no_zero_div_inst_q().clone(),
            r.field_inst_q().clone(),
        )
    }

    /// v4.35: a commutative ring record with the classification `s` written back.
    pub fn v435_comm_ring_with_sym(r: CompatCommRingState, s: &SymCommRing) -> CompatCommRingState {
        let ring = v435_ring_with_sym(r.to_ring().clone(), s.to_ring());
        r.with_to_ring(ring)
            .with_inv_fn_q(s.inv_fn_q().clone())
            .with_semiring_id_q(s.semiring_id_q().clone())
            .with_comm_semiring_inst(s.comm_semiring_inst().clone())
            .with_comm_ring_inst(s.comm_ring_inst().clone())
            .with_no_zero_div_inst_q(s.no_zero_div_inst_q().clone())
            .with_field_inst_q(s.field_inst_q().clone())
    }

    /// v4.35: a semiring record's classification as a `Sym.Arith.Semiring`.
    pub fn v435_semiring_to_sym(r: &CompatSemiringState) -> SymSemiring {
        SymSemiring::mk(
            r.id().clone(),
            r.r#type().clone(),
            r.u().clone(),
            r.semiring_inst().clone(),
            r.add_fn_q().clone(),
            r.mul_fn_q().clone(),
            r.pow_fn_q().clone(),
            r.nat_cast_fn_q().clone(),
        )
    }

    /// v4.35: a semiring record with the classification `s` written back.
    pub fn v435_semiring_with_sym(r: CompatSemiringState, s: &SymSemiring) -> CompatSemiringState {
        r.with_id(s.id().clone())
            .with_type(s.r#type().clone())
            .with_u(s.u().clone())
            .with_semiring_inst(s.semiring_inst().clone())
            .with_add_fn_q(s.add_fn_q().clone())
            .with_mul_fn_q(s.mul_fn_q().clone())
            .with_pow_fn_q(s.pow_fn_q().clone())
            .with_nat_cast_fn_q(s.nat_cast_fn_q().clone())
    }

    /// v4.35: a commutative semiring record's classification as a `Sym.Arith.CommSemiring`.
    pub fn v435_comm_semiring_to_sym(r: &CompatCommSemiringState) -> SymCommSemiring {
        SymCommSemiring::mk(
            v435_semiring_to_sym(r.to_semiring()),
            r.ring_id().clone(),
            r.comm_semiring_inst().clone(),
            r.add_right_cancel_inst_q().clone(),
            r.to_q_fn_q().clone(),
        )
    }

    /// v4.35: a commutative semiring record with the classification `s` written back.
    pub fn v435_comm_semiring_with_sym(
        r: CompatCommSemiringState,
        s: &SymCommSemiring,
    ) -> CompatCommSemiringState {
        let sr = v435_semiring_with_sym(r.to_semiring().clone(), s.to_semiring());
        r.with_to_semiring(sr)
            .with_ring_id(s.ring_id().clone())
            .with_comm_semiring_inst(s.comm_semiring_inst().clone())
            .with_add_right_cancel_inst_q(s.add_right_cancel_inst_q().clone())
            .with_to_q_fn_q(s.to_q_fn_q().clone())
    }
}
