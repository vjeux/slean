//! Computed constants of slean-grind's modules (`Lean.Meta.Tactic.Grind.Attr`, `Finish`, `Lookahead`):
//! with them in Rust, the modules initialize through `init!` steps instead of their
//! compiled initializers (spec 016 FR37). Ported by kernel perf (`cargo xtask abi-verify --init-gaps` lists what is left).

use lean_obj::{Nat, Obj};

/// `mkGrindAttr`'s `(ref : Name := by exact decl_name%)` (Grind/Attr.lean).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr._auto_1",
    module = "Lean.Meta.Tactic.Grind.Attr"
)]
pub fn mk_grind_attr_auto_1() -> Obj {
    crate::env::globals::by_exact_decl_name()
}

/// `registerAttr`'s `(ref : Name := by exact decl_name%)` (Grind/Attr.lean).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.registerAttr._auto_1",
    module = "Lean.Meta.Tactic.Grind.Attr"
)]
pub fn register_attr_auto_1() -> Obj {
    crate::env::globals::by_exact_decl_name()
}

/// `Action.maxIterationsDefault := 10000` (Grind/Finish.lean).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.maxIterationsDefault",
    module = "Lean.Meta.Tactic.Grind.Finish"
)]
pub fn action_max_iterations_default() -> Nat {
    Nat::small(10000)
}

/// `maxIterations := 10000` (Grind/Lookahead.lean, private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Lookahead.0.Lean.Meta.Grind.maxIterations",
    module = "Lean.Meta.Tactic.Grind.Lookahead"
)]
pub fn lookahead_max_iterations() -> Nat {
    Nat::small(10000)
}
