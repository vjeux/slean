//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.Enums`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.EnumInfo"
)]
pub struct EnumInfo {
    to_bit_vec: crate::init::prelude::Name,
    to_bit_vec_lemma: crate::init::prelude::Name,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EnumInfo;
}
