//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0), in part: the ring solver's step and degree
//! limits, `RingM`'s ring records and solver states, the ring of each term, and the monad-generic
//! `nonzeroChar?` (through its instances' `bind`/`pure` and `getRing`). The other generic helpers
//! (`mkVarCore`, …), `getNext?` (the queue's order is a Lean instance) and `getOne` (its update
//! goes through `MonadRing`) stay Lean's.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::types::{
    CompatCommRingState as CommRingState, CompatCommRingStateApi as CommRingStateApi,
};
use crate::handles::{Res, config, report_issue, sym, throw_error};
use lean_containers::{PersistentHashMapExt, TreeSetExt};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::grind::ring::comm_solver::Poly;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::arith::types::CommRing;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::State;
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_core::m;
use slean_core::rt::message::{indent_expr, of_text};
use slean_sym::name;

name! {
    SEMIRING_OF_NAT = "Lean.Grind.Semiring.ofNat",
    OF_NAT_OF_NAT = "OfNat.ofNat",
}

fn ext_id() -> usize {
    crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
        .get()
        .id()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `get'`: the ring solver's state in the goal.
pub fn get_prime(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    let s = g.with_state(|goal| goal.to_goal_state().sstates().get(id).cloned());
    match s {
        Some(s) => Ok(State::from_obj(s)),
        None => {
            crate::handles::panic_m("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds")
        }
    }
}

/// `modify' f`.
pub fn modify_with(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    crate::goal_types::modify_solver_state(g, id, |s| f(State::from_obj(s)).into_obj());
}

/// `checkMaxSteps`: the solver ran out of its `ringSteps`.
pub fn check_max_steps(g: &mut GoalM<'_>) -> Res<bool> {
    let steps = get_prime(g)?.steps().clone();
    Ok(steps >= *config(g).ring_steps())
}

/// `checkMaxDegree p`: `p` reached `ringMaxDegree`, reported once per goal.
pub fn check_max_degree(g: &mut GoalM<'_>, p: &Poly) -> Res<bool> {
    let d = slean_sym::arith::poly::poly_degree(p);
    if d < *config(g).ring_max_degree() {
        return Ok(false);
    }
    if !get_prime(g)?.reported_max_degree_issue() {
        modify_with(g, |s| s.with_reported_max_degree_issue(true));
        let ds = d.to_string();
        report_issue(
            g,
            m!(
                "ring polynomial degree ",
                of_text(&ds),
                " exceeds threshold `(ringMaxDegree := ",
                of_text(&ds),
                ")`"
            ),
        )?;
    }
    Ok(true)
}

/// `incSteps n`.
pub fn inc_steps(g: &mut GoalM<'_>, n: Nat) -> Res<()> {
    modify_with(g, move |s| {
        let k = s.steps().add(&n);
        s.with_steps(k)
    });
    Ok(())
}

/// `getRingId`.
pub fn get_ring_id(m: &mut RingM<'_>) -> Res<Nat> {
    Ok(m.ctx().ring_id().clone())
}

/// `RingM.getCommRing`: the ring's record in the arithmetic state.
pub fn get_comm_ring(m: &mut RingM<'_>) -> Res<CommRing> {
    slean_version::if_lt_4_36! {
        if true {
            return get_comm_ring_v435(m);
        }
    }
    let s = slean_sym::arith::types::get_arith_state(sym(m.inner_mut()))?;
    let i = m.ctx().ring_id().to_small().unwrap_or(usize::MAX);
    match s.rings().get(i) {
        Some(r) => Ok(r.clone()),
        None => throw_error(m.inner_mut(), m!("`grind` internal error, invalid ringId")),
    }
}

/// `RingM.getCommRingState`: the ring's solver state (empty before first use).
pub fn get_comm_ring_state(m: &mut RingM<'_>) -> Res<CommRingState> {
    let s = get_prime(m.inner_mut())?;
    Ok(crate::arith::comm_ring::types::state_get_ring(
        &s,
        m.ctx().ring_id(),
    ))
}

/// `checkCoeffDvd`.
pub fn check_coeff_dvd(m: &mut RingM<'_>) -> Res<bool> {
    Ok(m.ctx().check_coeff_dvd())
}

/// `getTermRingId? e`.
pub fn get_term_ring_id_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_ring_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `noZeroDivisorsInst?`.
pub fn no_zero_divisors_inst_q(m: &mut RingM<'_>) -> Res<LOption<Expr>> {
    Ok(get_comm_ring(m)?.no_zero_div_inst_q().clone())
}

/// `noZeroDivisors`.
pub fn no_zero_divisors(m: &mut RingM<'_>) -> Res<bool> {
    Ok(get_comm_ring(m)?.no_zero_div_inst_q().get().is_some())
}

/// `hasChar`.
pub fn has_char(m: &mut RingM<'_>) -> Res<bool> {
    Ok(get_comm_ring(m)?.to_ring().char_inst_q().get().is_some())
}

/// `getCharInst`.
pub fn get_char_inst(m: &mut RingM<'_>) -> Res<Prod<Expr, Nat>> {
    let r = get_comm_ring(m)?;
    match r.to_ring().char_inst_q().get() {
        Some(c) => Ok(c.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, ring does not have a characteristic"),
        ),
    }
}

/// `isField`.
pub fn is_field(m: &mut RingM<'_>) -> Res<bool> {
    Ok(get_comm_ring(m)?.field_inst_q().get().is_some())
}

/// `isQueueEmpty`.
pub fn is_queue_empty(m: &mut RingM<'_>) -> Res<bool> {
    Ok(TreeSetExt::is_empty(get_comm_ring_state(m)?.queue()))
}

/// `setTermRingId e`.
pub fn set_term_ring_id(m: &mut RingM<'_>, e: Expr) -> Res<()> {
    let id = get_ring_id(m)?;
    if let Some(id2) = get_term_ring_id_q(m.inner_mut(), &e)?.get().cloned() {
        if id2 != id {
            report_issue(
                m.inner_mut(),
                m!("expression in two different rings", indent_expr(&e)),
            )?;
        }
        return Ok(());
    }
    modify_with(m.inner_mut(), move |s| {
        let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_ring_id())
            .clone()
            .insert(ExprPtr::mk(e), id);
        s.with_expr_to_ring_id(map.into_obj())
    });
    Ok(())
}

/// `mkOne u type semiringInst` (private): the canonical `OfNat.ofNat 1`.
pub fn mk_one(m: &mut RingM<'_>, u: Level, ty: Expr, semiring_inst: Expr) -> Res<Expr> {
    let n = slean_data::vocab::expr::mk_raw_nat_lit(Nat::small(1));
    let us = || List::from_vec(vec![u.clone()]);
    let of_nat_inst = [ty.clone(), semiring_inst, n.clone()].into_iter().fold(
        Expr::r#const(SEMIRING_OF_NAT.get().clone(), us()),
        Expr::app,
    );
    let e = [ty, n, of_nat_inst]
        .into_iter()
        .fold(Expr::r#const(OF_NAT_OF_NAT.get().clone(), us()), Expr::app);
    let e = slean_sym::canon::sym_canon(sym(m.inner_mut()), e)?;
    slean_sym::sym_m::share_common(sym(m.inner_mut()), e)
}

/// `getNext?`: the queue's least constraint, removed, one step counted.
pub fn get_next_q(
    m: &mut RingM<'_>,
) -> Res<Option<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr>> {
    use lean_containers::tree_set::TreeSetExt;
    let s = get_comm_ring_state(m)?;
    let Some(c) = s.queue().min().cloned() else {
        return Ok(None);
    };
    let c2 = c.clone();
    crate::arith::comm_ring::types::modify_comm_ring_state(m, move |s| {
        let q = s
            .queue()
            .clone()
            .erase(crate::arith::comm_ring::types::eq_cnstr_compare, &c2);
        s.with_queue(q)
    });
    inc_steps(m.inner_mut(), Nat::small(1))?;
    Ok(Some(c))
}

/// `getNext?`'s C entry signature.
pub fn entry_get_next_q(
    m: &mut RingM<'_>,
) -> Res<LOption<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr>> {
    Ok(LOption::from_option(get_next_q(m)?))
}

/// `RingM.modifyCommRing f`: the ring's record in the arithmetic state updated (`Array.modify`:
/// unchanged out of range).
pub fn modify_comm_ring(m: &mut RingM<'_>, f: impl FnOnce(CommRing) -> CommRing) {
    slean_version::if_lt_4_36! {
        if true {
            return modify_comm_ring_v435(m, f);
        }
    }
    use lean_types::lean::meta::sym::arith::types::StateApi as ArithStateApi;
    let i = m.ctx().ring_id().to_small().unwrap_or(usize::MAX);
    slean_sym::arith::types::modify_arith_state(sym(m.inner_mut()), move |s| {
        let mut rings: Vec<CommRing> = s.rings().iter().cloned().collect();
        if let Some(r) = rings.get_mut(i) {
            *r = f(r.clone());
        }
        s.with_rings(LArray::from_vec(rings))
    });
}

/// `getOne`: the ring's `1` (made and recorded on first use), internalized unless already denoted.
pub fn get_one(m: &mut RingM<'_>) -> Res<Expr> {
    slean_version::if_lt_4_36! {
        if true {
            return get_one_v435(m);
        }
    }
    use lean_types::lean::meta::sym::arith::types::{CommRingApi, RingApi};
    let ring = get_comm_ring(m)?.to_ring().clone();
    let one = match ring.one_q().get() {
        Some(one) => one.clone(),
        None => {
            let one = mk_one(
                m,
                ring.u().clone(),
                ring.r#type().clone(),
                ring.semiring_inst().clone(),
            )?;
            let o = one.clone();
            // `modifyRing fun s => { s with one? := some one }` through `modifyCommRing`.
            modify_comm_ring(m, move |cr| {
                let r = cr.to_ring().clone().with_one_q(LOption::some(o));
                cr.with_to_ring(r)
            });
            one
        }
    };
    let st = get_comm_ring_state(m)?;
    let denoted = PersistentHashMap::<ExprPtr, lean_obj::Obj>::cast_ref(
        crate::arith::comm_ring::types::comm_ring_state_to_ring(&st).denote(),
    )
    .find(&ExprPtr::mk(one.clone()))
    .is_some();
    if !denoted {
        crate::internalize::internalize_impl(
            m.inner_mut(),
            one.clone(),
            Nat::small(0),
            LOption::none(),
        )?;
    }
    Ok(one)
}

/// `RingM.modifyCommRing`'s C entry signature (`f` a Lean function).
pub fn entry_modify_comm_ring(m: &mut RingM<'_>, f: lean_obj::Obj) -> Res<()> {
    modify_comm_ring(m, move |cr| {
        CommRing::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(cr.into_obj()))
    });
    Ok(())
}

/// `RingM.modifyCommRingState`'s C entry signature (`f` a Lean function; the update is
/// `State.modifyRing`, Rust in `types`).
pub fn entry_modify_comm_ring_state(m: &mut RingM<'_>, f: lean_obj::Obj) -> Res<()> {
    crate::arith::comm_ring::types::modify_comm_ring_state(m, move |s| {
        CommRingState::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(s.into_obj()))
    });
    Ok(())
}

/// `nonzeroChar? [Monad m] [MonadRing m] : m (Option Nat)`, monad-generic (its compiled callers
/// pass the instances): `getRing`, then `pure (some c)` when the ring's characteristic `c` is
/// nonzero, else `pure none`.
pub fn nonzero_char_q_red_arg(monad: lean_obj::Obj, monad_ring: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::meta::sym::arith::monad_ring::{MonadRing, MonadRingApi as _};
    let d = slean_data::monad::Dict::of(&monad);
    let get_ring = MonadRing::<lean_obj::Obj>::cast_ref(&monad_ring)
        .get_ring()
        .clone();
    d.bind_with(get_ring, vec![d.inst()], |c, ring| {
        use lean_types::lean::meta::sym::arith::types::{Ring, RingApi as _};
        let r = match Ring::cast_ref(&ring).char_inst_q().get() {
            Some(ci) if !ci.snd().is_zero() => LOption::some(ci.snd().clone()),
            _ => LOption::none(),
        };
        slean_data::monad::Dict::of(&c[0]).pure(r.into_obj())
    })
}

/// `nonzeroChar?`, its erased monad argument dropped.
pub fn nonzero_char_q(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    monad_ring: lean_types::lean::meta::sym::arith::monad_ring::MonadRing<lean_obj::Obj>,
) -> lean_obj::Obj {
    nonzero_char_q_red_arg(monad.into_obj(), monad_ring.into_obj())
}


// ---- v4.35 (RingM.lean of v4.35.0): the ring's record, classification and solver state together,
// lives in the solver's own state (`get'`), not in `Sym.Arith.State` ----
slean_version::if_lt_4_36! {
    use super::types::{v435_comm_ring_to_sym, v435_comm_ring_with_sym};
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::StateApi as _;

    /// v4.35 `RingM.getCommRing`: `(← get').rings[ringId]`, or the internal error; the record's
    /// classification as the `Sym.Arith.CommRing` the ports read.
    fn get_comm_ring_v435(m: &mut RingM<'_>) -> Res<CommRing> {
        Ok(v435_comm_ring_to_sym(&get_comm_ring_record_v435(m)?))
    }

    /// v4.35 `RingM.getCommRing` itself: the solver's ring record.
    pub fn get_comm_ring_record_v435(m: &mut RingM<'_>) -> Res<CommRingState> {
        let s = get_prime(m.inner_mut())?;
        let i = m.ctx().ring_id().to_small().unwrap_or(usize::MAX);
        match s.rings().get(i) {
            Some(r) => Ok(r.clone()),
            None => throw_error(m.inner_mut(), m!("`grind` internal error, invalid ringId")),
        }
    }

    /// v4.35 `RingM.modifyCommRing f`: `modify' fun s => { s with rings := s.rings.modify ringId f }`
    /// (unchanged out of range).
    pub fn modify_comm_ring_record_v435(
        m: &mut RingM<'_>,
        f: impl FnOnce(CommRingState) -> CommRingState,
    ) {
        let i = m.ctx().ring_id().to_small().unwrap_or(usize::MAX);
        modify_with(m.inner_mut(), move |s| {
            let mut rings: Vec<CommRingState> = s.rings().iter().cloned().collect();
            if let Some(r) = rings.get_mut(i) {
                *r = f(r.clone());
            }
            s.with_rings(LArray::from_vec(rings))
        });
    }

    /// `modifyCommRing` over the classification view: the update written back to the record.
    fn modify_comm_ring_v435(m: &mut RingM<'_>, f: impl FnOnce(CommRing) -> CommRing) {
        modify_comm_ring_record_v435(m, move |r| {
            let s = f(v435_comm_ring_to_sym(&r));
            v435_comm_ring_with_sym(r, &s)
        });
    }

    /// v4.35 `getOne`: the ring's `1` when recorded; else made, recorded and internalized.
    fn get_one_v435(m: &mut RingM<'_>) -> Res<Expr> {
        use lean_types::lean::meta::sym::arith::types::{CommRingApi, RingApi};
        let ring = get_comm_ring(m)?.to_ring().clone();
        if let Some(one) = ring.one_q().get() {
            return Ok(one.clone());
        }
        let one = mk_one(
            m,
            ring.u().clone(),
            ring.r#type().clone(),
            ring.semiring_inst().clone(),
        )?;
        let o = one.clone();
        modify_comm_ring(m, move |cr| {
            let r = cr.to_ring().clone().with_one_q(LOption::some(o));
            cr.with_to_ring(r)
        });
        crate::internalize::internalize_impl(
            m.inner_mut(),
            one.clone(),
            Nat::small(0),
            LOption::none(),
        )?;
        Ok(one)
    }

    /// v4.35 `RingM.getCommRing`'s export: the record itself (compiled callers read its state).
    pub fn entry_get_comm_ring_v435(m: &mut RingM<'_>) -> Res<CommRingState> {
        get_comm_ring_record_v435(m)
    }

    /// v4.35 `RingM.modifyCommRing`'s export (`f` a Lean function over the record).
    pub fn entry_modify_comm_ring_v435(m: &mut RingM<'_>, f: lean_obj::Obj) -> Res<()> {
        modify_comm_ring_record_v435(m, move |r| {
            CommRingState::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(r.into_obj()))
        });
        Ok(())
    }
}
