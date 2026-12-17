//! Lean module `Init.Data.String.Defs`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("String.Pos", trivial)]
pub struct StringPos {
    offset: crate::init::prelude::PosRaw,
}

#[lean_obj::lean_struct("String.Slice")]
pub struct Slice {
    str: lean_obj::LString,
    start_inclusive: StringPos,
    end_exclusive: StringPos,
}

#[lean_obj::lean_struct("String.Slice.Pos", trivial)]
pub struct SlicePos {
    offset: crate::init::prelude::PosRaw,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct StringPos;
    pub struct Slice;
    pub struct SlicePos;
}
