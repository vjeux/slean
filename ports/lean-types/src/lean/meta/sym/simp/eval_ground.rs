//! Lean module `Lean.Meta.Sym.Simp.EvalGround`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.EvalStepConfig")]
pub struct EvalStepConfig {
    max_exponent: lean_obj::Nat,
    max_shift_left: lean_obj::Nat,
    bit_vec_of_nat: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EvalStepConfig;
}
