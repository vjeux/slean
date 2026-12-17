//! Lean module `Init.Omega.Constraint`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Omega.Constraint")]
#[derive(LeanBEq, LeanRepr, LeanDecidableEq)]
#[lean(owned(DecidableEq))]
pub struct Constraint {
    lower_bound: crate::Option<lean_obj::Int>,
    upper_bound: crate::Option<lean_obj::Int>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Constraint;
}
