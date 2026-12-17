//! Lean module `Lean.Meta.Tactic.NormCast`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.NormCast.Label")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::meta::tactic::norm_cast::Label::Elim)]
pub enum Label {
    Elim,
    Move,
    Squash,
}

#[lean_obj::lean_struct("Lean.Meta.NormCast.NormCastExtension")]
pub struct NormCastExtension {
    up: lean_obj::Obj,
    down: lean_obj::Obj,
    squash: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct NormCastExtension;
}
