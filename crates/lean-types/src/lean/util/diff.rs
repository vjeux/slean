//! Lean module `Lean.Util.Diff`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Diff.Action")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::util::diff::Action::Insert)]
pub enum Action {
    Insert,
    Delete,
    Skip,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
