//! Lean module `Lean.Meta.Tactic.Grind.NormSym`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.NormSymTheorems")]
pub struct NormSymTheorems {
    pre: crate::lean::meta::sym::simp::theorems::Theorems,
    post: crate::lean::meta::sym::simp::theorems::Theorems,
    dsimp: crate::lean::meta::sym::d_simp::rewrite::Decls,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct NormSymTheorems;
}
