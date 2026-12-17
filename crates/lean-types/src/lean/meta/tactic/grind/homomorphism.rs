//! Lean module `Lean.Meta.Tactic.Grind.Homomorphism`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.Homo.State")]
pub struct State {
    cache: lean_obj::Obj,
    internalized: lean_obj::Obj,
    initialized: bool,
    thms: crate::lean::meta::sym::simp::theorems::Theorems,
    preds: lean_obj::Obj,
    source_types: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
