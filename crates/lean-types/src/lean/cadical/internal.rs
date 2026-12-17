//! Lean module `Lean.Cadical.Internal`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Cadical.Internal.Status")]
#[derive(LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::cadical::internal::Status::Satisfiable)]
pub enum Status {
    Satisfiable,
    Unsatisfiable,
    Unknown,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
