//! Lean module `Lean.Meta.Tactic.Grind.VarRename`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.VarRename", trivial)]
pub struct VarRename {
    map: crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct VarRename;
}
