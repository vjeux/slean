//! Lean module `Lean.Meta.Tactic.Grind.BVDecide.Types`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.BVDecide.Caches")]
pub struct Caches {
    reduction: lean_obj::Obj,
    rewrite_simp: lean_obj::Obj,
    rewrite_d_simp: lean_obj::Obj,
    ac: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Caches;
}
