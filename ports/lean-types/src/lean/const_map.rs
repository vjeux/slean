//! Lean module `Lean.ConstMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ConstMap")]
pub struct ConstMap {
    #[lean("map₁")]
    map1: crate::lean::const_trie::ImportedConsts<crate::lean::declaration::ConstantInfo>,
    #[lean("map₂")]
    map2: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ConstMap;
}
