//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's step and degree limits,
//! `RingM`'s ring record (`RingM.getCommRing`, `RingM.modifyCommRing`), the ring of each term
//! (`getTermRingId?`, `setTermRingId`), the ring's properties (`noZeroDivisors`, `hasChar`, …),
//! the queue (`isQueueEmpty`, `getNext?`), `mkVar`, and the monad-generic `nonzeroChar?` (through
//! its instances' `bind`/`pure` and `getRing`). The generic `mkVarCore` is `arith_insts`'.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::message::{indent_expr, of_text};
use crate::grind::handles::{Res, config, report_issue, throw_error};
use crate::m;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::grind::ring::comm_solver::Poly;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRing, CommRingApi as _, EqCnstr, RingApi as _, State,
};
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_rt::containers::{PersistentHashMapExt, TreeSetExt};

fn ext_id() -> usize {
    crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
        .get()
        .id()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `get'`: the ring solver's state in the goal.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.get'", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_prime(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    let s = g.with_state(|goal| goal.to_goal_state().sstates().get(id).cloned());
    match s {
        Some(s) => Ok(State::from_obj(s)),
        None => crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        ),
    }
}

/// `modify' f`.
pub fn modify_with(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    crate::grind::goal_types::modify_solver_state(g, id, |s| f(State::from_obj(s)).into_obj());
}

/// `checkMaxSteps`: the solver ran out of its `ringSteps`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.checkMaxSteps", boxed, red_arg(x0 borrowed, x2 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn check_max_steps(g: &mut GoalM<'_>) -> Res<bool> {
    let steps = get_prime(g)?.steps().clone();
    Ok(steps >= *config(g).ring_steps())
}

/// `checkMaxDegree p`: `p` reached `ringMaxDegree`, reported once per goal.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.checkMaxDegree", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn check_max_degree(g: &mut GoalM<'_>, p: &Poly) -> Res<bool> {
    let d = crate::sym::arith::poly::poly_degree(p);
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.incSteps", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn inc_steps(g: &mut GoalM<'_>, n: Nat) -> Res<()> {
    modify_with(g, move |s| {
        let k = s.steps().add(&n);
        s.with_steps(k)
    });
    Ok(())
}

/// `getRingId`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getRingId", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_ring_id(m: &mut RingM<'_>) -> Res<Nat> {
    Ok(m.ctx().ring_id().clone())
}

/// `RingM.getCommRing`: the ring's record in the solver state.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.RingM.getCommRing", boxed)]
pub fn get_comm_ring(m: &mut RingM<'_>) -> Res<CommRing> {
    let s = get_prime(m.inner_mut())?;
    let i = m.ctx().ring_id().to_small().unwrap_or(usize::MAX);
    match s.rings().get(i) {
        Some(r) => Ok(r.clone()),
        None => throw_error(m.inner_mut(), m!("`grind` internal error, invalid ringId")),
    }
}

/// `Array.modify a i f`: `a` with its `i`-th element replaced by `f` of it (unchanged out of
/// range), in place when the array is exclusive.
pub(crate) fn arr_modify<T: Value>(a: LArray<T>, i: &Nat, f: impl FnOnce(T) -> T) -> LArray<T> {
    let Some(i) = i.to_small() else {
        return a;
    };
    if i >= a.len() {
        return a;
    }
    let mut a = a;
    {
        let mut m = a.make_mut();
        let x = m.take(i);
        m.set(i, f(x));
    }
    a
}

/// `RingM.modifyCommRing f`: `modify' fun s => { s with rings := s.rings.modify ringId f }`.
pub fn modify_comm_ring(m: &mut RingM<'_>, f: impl FnOnce(CommRing) -> CommRing) {
    let ring_id = m.ctx().ring_id().clone();
    modify_with(m.inner_mut(), move |s| {
        let rings = s.rings().clone();
        let s = s.with_rings(LArray::new());
        s.with_rings(arr_modify(rings, &ring_id, f))
    });
}

/// `RingM.modifyCommRing`'s C entry signature (`f` a Lean function).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.RingM.modifyCommRing", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_modify_comm_ring(m: &mut RingM<'_>, f: lean_obj::Obj) -> Res<()> {
    modify_comm_ring(m, move |cr| {
        CommRing::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(cr.into_obj()))
    });
    Ok(())
}

/// `checkCoeffDvd`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.checkCoeffDvd", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn check_coeff_dvd(m: &mut RingM<'_>) -> Res<bool> {
    Ok(m.ctx().check_coeff_dvd())
}

/// `getTermRingId? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getTermRingId?", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_term_ring_id_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_ring_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `noZeroDivisorsInst?`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.noZeroDivisorsInst?", boxed)]
pub fn no_zero_divisors_inst_q(m: &mut RingM<'_>) -> Res<LOption<Expr>> {
    Ok(get_comm_ring(m)?.no_zero_div_inst_q().clone())
}

/// `noZeroDivisors`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.noZeroDivisors", boxed)]
pub fn no_zero_divisors(m: &mut RingM<'_>) -> Res<bool> {
    Ok(get_comm_ring(m)?.no_zero_div_inst_q().get().is_some())
}

/// `hasChar`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.hasChar", boxed)]
pub fn has_char(m: &mut RingM<'_>) -> Res<bool> {
    Ok(get_comm_ring(m)?.to_ring().char_inst_q().get().is_some())
}

/// `getCharInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getCharInst", boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.isField", boxed)]
pub fn is_field(m: &mut RingM<'_>) -> Res<bool> {
    Ok(get_comm_ring(m)?.field_inst_q().get().is_some())
}

/// `isQueueEmpty`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.isQueueEmpty", boxed)]
pub fn is_queue_empty(m: &mut RingM<'_>) -> Res<bool> {
    Ok(TreeSetExt::is_empty(get_comm_ring(m)?.queue()))
}

/// `getNext?`: the queue's least constraint, removed, one step counted.
pub fn get_next_q(m: &mut RingM<'_>) -> Res<Option<EqCnstr>> {
    let s = get_comm_ring(m)?;
    let Some(c) = s.queue().min().cloned() else {
        return Ok(None);
    };
    let c2 = c.clone();
    modify_comm_ring(m, move |s| {
        let q = s
            .queue()
            .clone()
            .erase(crate::grind::arith::comm_ring::types::eq_cnstr_compare, &c2);
        s.with_queue(q)
    });
    inc_steps(m.inner_mut(), Nat::small(1))?;
    Ok(Some(c))
}

/// `getNext?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getNext?", boxed)]
pub fn entry_get_next_q(m: &mut RingM<'_>) -> Res<LOption<EqCnstr>> {
    Ok(LOption::from_option(get_next_q(m)?))
}

/// `setTermRingId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.setTermRingId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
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

/// `mkVar e`: `mkVarCore e` at `RingM`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkVar", boxed)]
pub fn mk_var(m: &mut RingM<'_>, e: Expr) -> Res<Nat> {
    super::arith_insts::mk_var_core(&mut super::arith_insts::RingArith(m), &e)
}

/// `nonzeroChar? [Monad m] [MonadRing m] : m (Option Nat)`, monad-generic (its compiled callers
/// pass the instances): `getRing`, then `pure (some c)` when the ring's characteristic `c` is
/// nonzero, else `pure none`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.nonzeroChar?._redArg")]
pub fn nonzero_char_q_red_arg(monad: lean_obj::Obj, monad_ring: lean_obj::Obj) -> lean_obj::Obj {
    let d = crate::data::monad::Dict::of(&monad);
    // `MonadRing.getRing`: the class's first field.
    let get_ring = match monad_ring.ctor() {
        Some(c) => c.field(0).clone(),
        None => unreachable!("a `MonadRing` instance is a structure"),
    };
    d.bind_with(get_ring, vec![d.inst()], |c, ring| {
        use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::Ring;
        let r = match Ring::cast_ref(&ring).char_inst_q().get() {
            Some(ci) if !ci.snd().is_zero() => LOption::some(ci.snd().clone()),
            _ => LOption::none(),
        };
        crate::data::monad::Dict::of(&c[0]).pure(r.into_obj())
    })
}

/// `nonzeroChar?`, its erased monad argument dropped.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.nonzeroChar?", erased = [0])]
pub fn nonzero_char_q(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    monad_ring: lean_obj::Obj,
) -> lean_obj::Obj {
    nonzero_char_q_red_arg(monad.into_obj(), monad_ring)
}

/// `nonzeroChar?` at a solver monad: the ring's characteristic when nonzero.
pub fn nonzero_char<'a, A: super::arith_insts::RingOps<'a>>(d: &mut A) -> Res<Option<Nat>> {
    Ok(match d.get_ring()?.char_inst_q().get() {
        Some(ci) if !ci.snd().is_zero() => Some(ci.snd().clone()),
        _ => None,
    })
}

/// `nonzeroCharInst?` at a solver monad: the ring's `IsCharP` instance and characteristic when
/// the characteristic is nonzero.
pub fn nonzero_char_inst<'a, A: super::arith_insts::RingOps<'a>>(
    d: &mut A,
) -> Res<Option<(Expr, Nat)>> {
    Ok(match d.get_ring()?.char_inst_q().get() {
        Some(ci) if !ci.snd().is_zero() => Some((ci.fst().clone(), ci.snd().clone())),
        _ => None,
    })
}
