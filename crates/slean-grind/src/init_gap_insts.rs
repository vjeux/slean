//! Initializer-computed instances of grind's modules, ported by hand so that each module's
//! initializer has nothing computed left (spec 002 FR46 init-gaps; compiler-ir, from kernel-perf's
//! link-check slice): `Arith.Linear.LinearM`'s `instMonadRingStateLinearM` lambdas (the instance
//! itself is a generated constant; src/Lean/Meta/Tactic/Grind/Arith/Linear/LinearM.lean),
//! `EMatchDiagnostics`' boxed constant (EMatchDiagnostics.lean) and `Arith.Types`'
//! `instInhabitedState` (Arith/Types.lean).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};

lean_obj::import! {
    pap fn modify_comm_ring_state(f: Obj) -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed" / 13;
    pap fn set_ring_state(f: Obj) -> Closure = "l_Lean_Meta_Grind_Arith_Linear_instMonadRingStateLinearM___lam__1" / 2;
}

/// `getRingState`'s continuation (`instMonadRingStateLinearM._lam_0`): `pure s.toRingState`.
pub fn inst_monad_ring_state_linear_m_lam_0(
    _m: &mut lean_types::monad::RingM<'_>,
    s: &Obj,
) -> crate::handles::Res<Obj> {
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
        CommRingState, CommRingStateApi as _,
    };
    Ok(CommRingState::cast_ref(s)
        .to_ring_state()
        .clone()
        .into_obj())
}

/// `fun s => { s with toRingState := f s.toRingState }` (`instMonadRingStateLinearM._lam_1`).
pub fn inst_monad_ring_state_linear_m_lam_1(f: Obj, s: Obj) -> Obj {
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
        CommRingState, CommRingStateApi as _,
    };
    let s = CommRingState::from_obj(s);
    let rs = lean_obj::Value::from_obj(
        Closure::from_obj(f).apply1(s.to_ring_state().clone().into_obj()),
    );
    s.with_to_ring_state(rs).into_obj()
}

/// `modifyRingState f := withRingM do modifyRingState f` (`instMonadRingStateLinearM._lam_2`):
/// `RingM`'s `modifyCommRingState` with `_lam_1 f`, in `withRingM`.
pub fn inst_monad_ring_state_linear_m_lam_2(
    m: &mut lean_types::monad::LinearM<'_>,
    f: Obj,
) -> crate::handles::Res<Obj> {
    crate::arith::linear::linear_m::entry_with_ring_m(
        m,
        modify_comm_ring_state(set_ring_state(f).into_obj()).into_obj(),
    )
}

/// `EMatchDiagnostics`' boxed `0 : USize` of the specialized `get!`'s `panic` (`…spec_4.
/// _boxed_const_1`).
pub fn ematch_diagnostics_get_bang_panic_boxed_const_1() -> Obj {
    use lean_types::BoxedApi as _;
    lean_types::Boxed::<usize>::new(0).into_obj()
}

/// `Arith.Types`' `instInhabitedState.default` (`structure State deriving Inhabited`): `{}`, the
/// field-less `State.mk` (a scalar).
pub fn arith_inst_inhabited_state_default() -> Obj {
    Obj::boxed(0)
}

/// `Arith.Types`' `instInhabitedState`: `⟨instInhabitedState.default⟩` (a one-field class).
pub fn arith_inst_inhabited_state() -> Obj {
    arith_inst_inhabited_state_default()
}
