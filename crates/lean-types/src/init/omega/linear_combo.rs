//! Lean module `Init.Omega.LinearCombo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Omega.LinearCombo")]
#[derive(LeanRepr, LeanDecidableEq)]
#[lean(owned(DecidableEq))]
pub struct LinearCombo {
    r#const: lean_obj::Int,
    coeffs: crate::List<lean_obj::Int>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LinearCombo;
}
