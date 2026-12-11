//! Port of the instances of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Types.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the per-goal state classes' liftings
//! through `MonadLift m n`, and `MonadRingState m` from `MonadCommRingState m` over `Monad m`.
//!
//! Monad-generic: the entries build the dictionaries through the ones compiled callers pass
//! (spec 002 DEC-4), with slean-sym's helpers for Sym.Arith's same-shaped instances.
//!
//! Safe code over lean-types handles; entries from export!.

#![forbid(unsafe_code)]

use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Monad, MonadLift};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingState, CommRingStateApi as _, MonadCommRingState, MonadCommRingStateApi as _,
    MonadRingState, MonadRingStateApi as _, MonadSemiringState, MonadSemiringStateApi as _,
    RingState,
};
use slean_sym::arith::monad_insts::{lift, lift1, map_pure, modify_field};

/// `instance [MonadLift m n] [MonadRingState m] : MonadRingState n`.
pub fn inst_monad_ring_state_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadRingState<Obj>,
) -> MonadRingState<Obj> {
    let get = lift(&inst_lift, inst.get_ring_state().clone());
    MonadRingState::mk(get, lift1(&inst_lift, inst.modify_ring_state().clone()))
}

/// `instance [MonadLift m n] [MonadCommRingState m] : MonadCommRingState n`.
pub fn inst_monad_comm_ring_state_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadCommRingState<Obj>,
) -> MonadCommRingState<Obj> {
    let get = lift(&inst_lift, inst.get_comm_ring_state().clone());
    MonadCommRingState::mk(
        get,
        lift1(&inst_lift, inst.modify_comm_ring_state().clone()),
    )
}

/// `instance [MonadLift m n] [MonadSemiringState m] : MonadSemiringState n`.
pub fn inst_monad_semiring_state_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst: MonadSemiringState<Obj>,
) -> MonadSemiringState<Obj> {
    let get = lift(&inst_lift, inst.get_semiring_state().clone());
    MonadSemiringState::mk(get, lift1(&inst_lift, inst.modify_semiring_state().clone()))
}

/// `instance [Monad m] [MonadCommRingState m] : MonadRingState m`: `getRingState := return
/// (← getCommRingState).toRingState`, `modifyRingState f := modifyCommRingState fun s => { s with
/// toRingState := f s.toRingState }`.
pub fn inst_monad_ring_state_of_monad_of_monad_comm_ring_state(
    monad: Monad<Obj>,
    inst: MonadCommRingState<Obj>,
) -> MonadRingState<Obj> {
    let get = map_pure(&monad, inst.get_comm_ring_state().clone(), |s| {
        CommRingState::from_obj(s)
            .to_ring_state()
            .clone()
            .into_obj()
    });
    let modify = modify_field(
        inst.modify_comm_ring_state().clone(),
        |s| {
            CommRingState::cast_ref(s)
                .to_ring_state()
                .clone()
                .into_obj()
        },
        |s, x| {
            CommRingState::from_obj(s)
                .with_to_ring_state(RingState::from_obj(x))
                .into_obj()
        },
    );
    MonadRingState::mk(get, modify)
}
