//! Lean module `Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin.0.Fin.Value")]
pub struct Value {
    n: lean_obj::Nat,
    value: crate::init::prelude::Fin,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Value;
}
