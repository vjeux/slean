//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.Structures`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Structures.0.Lean.Meta.Tactic.BVDecide.Normalize.ProjInfo"
)]
pub struct ProjInfo {
    arity: lean_obj::Nat,
    offset: lean_obj::Nat,
    ctor_name: crate::init::prelude::Name,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ProjInfo;
}
