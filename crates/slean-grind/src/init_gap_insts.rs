//! Initializer-computed instances of grind's modules, ported by hand so that each module's
//! initializer has nothing computed left (spec 002 FR46 init-gaps; compiler-ir, from kernel-perf's
//! link-check slice): `Arith.Types`' `instInhabitedState` (src/Lean/Meta/Tactic/Grind/Arith/
//! Types.lean, `structure State deriving Inhabited`; abi-gen leaves derived instances to
//! lean-derive).

use lean_obj::Obj;

/// `Arith.Types`' `instInhabitedState.default`: `{}`, the field-less `State.mk` (a scalar).
pub fn arith_inst_inhabited_state_default() -> Obj {
    Obj::boxed(0)
}

/// `Arith.Types`' `instInhabitedState`: `⟨instInhabitedState.default⟩` (a one-field class).
pub fn arith_inst_inhabited_state() -> Obj {
    arith_inst_inhabited_state_default()
}
