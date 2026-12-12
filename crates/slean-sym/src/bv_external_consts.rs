//! `Lean.Meta.Tactic.BVDecide.External`'s initializer-computed boxed constants
//! (src/Lean/Meta/Tactic/BVDecide/External.lean, `SatOptions`), so that the module's initializer has
//! nothing computed left (spec 002 FR46 init-gaps). Ported by compiler-ir (kernel-perf's link-check
//! slice).

use lean_obj::Obj;

/// `SatOptions.ofMode._closed_3._boxed_const_1`: `Int32.ofNat 0`, boxed (a `UInt32`-sized scalar,
/// so a scalar box).
pub fn sat_options_of_mode_boxed_const_1() -> Obj {
    Obj::boxed(0)
}

/// `SatOptions.addIncremental._closed_2._boxed_const_1`: `Int32.ofNat 2`, boxed.
pub fn sat_options_add_incremental_boxed_const_1() -> Obj {
    Obj::boxed(2)
}
