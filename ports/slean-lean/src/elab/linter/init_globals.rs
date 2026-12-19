//! Computed constants of slean-linter's modules (`Lean.Linter.Sets`): with them in Rust, the
//! modules initialize through `init!` steps instead of their compiled initializers (spec 016
//! FR37). Ported by kernel perf (`cargo xtask abi-verify --init-gaps` lists what is left).

use lean_obj::Obj;

/// `registerSet`'s `(ref : Name := by exact decl_name%)` (Linter/Sets.lean).
#[lean_obj::lean_export("Lean.Linter.registerSet._auto_1", module = "Lean.Linter.Sets")]
pub fn register_set_auto_1() -> Obj {
    crate::env::globals::by_exact_decl_name()
}
