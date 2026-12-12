//! Computed constants of slean-grind's modules (`Lean.Meta.Tactic.Grind.Attr`, `Finish`,
//! `Arith.Util`): with them in Rust, the modules initialize through `init!` steps instead of their
//! compiled initializers (spec 016 FR37). Ported by kernel perf (`abi-gen --exports --init-gaps`).

use lean_obj::{Nat, Obj};

/// `mkGrindAttr`'s `(ref : Name := by exact decl_name%)` (Grind/Attr.lean).
pub fn mk_grind_attr_auto_1() -> Obj {
    slean_env::globals::by_exact_decl_name()
}

/// `registerAttr`'s `(ref : Name := by exact decl_name%)` (Grind/Attr.lean).
pub fn register_attr_auto_1() -> Obj {
    slean_env::globals::by_exact_decl_name()
}

/// `Action.maxIterationsDefault := 10000` (Grind/Finish.lean).
pub fn action_max_iterations_default() -> Nat {
    Nat::small(10000)
}

/// `____intModuleMarker____ : Bool := true` (Grind/Arith/Util.lean), unboxed.
pub fn int_module_marker() -> u8 {
    u8::from(true)
}
