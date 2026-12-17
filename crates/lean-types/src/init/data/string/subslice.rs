//! Lean module `Init.Data.String.Subslice`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("String.Slice.Subslice")]
pub struct Subslice {
    start_inclusive: crate::init::data::string::defs::SlicePos,
    end_exclusive: crate::init::data::string::defs::SlicePos,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Subslice;
}
