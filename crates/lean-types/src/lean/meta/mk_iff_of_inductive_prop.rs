//! Lean module `Lean.Meta.MkIffOfInductiveProp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.Shape")]
pub struct Shape {
    variables_kept: crate::List<crate::Boxed<bool>>,
    neqs: crate::Option<lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Shape;
}
