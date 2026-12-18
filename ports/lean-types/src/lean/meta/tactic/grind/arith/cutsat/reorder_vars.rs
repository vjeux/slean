//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat.ReorderVars`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.VarInfo")]
#[derive(LeanInhabited)]
#[lean(default = <VarInfo as VarInfoApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct VarInfo {
    max_lower_coeff: lean_obj::Nat,
    max_upper_coeff: lean_obj::Nat,
    max_dvd_coeff: lean_obj::Nat,
    min_coeff: lean_obj::Nat,
    penalty: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct VarInfo;
}
