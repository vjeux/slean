//! Lean module `Lean.Data.DeclarationRange`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.DeclarationLocation")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(default = <DeclarationLocation as DeclarationLocationApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <DeclarationRange as crate::derive::Inhabited>::default_value()))]
pub struct DeclarationLocation {
    module: crate::init::prelude::Name,
    range: DeclarationRange,
}

#[lean_obj::lean_struct("Lean.DeclarationRange")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(default = <DeclarationRange as DeclarationRangeApi>::mk(<crate::lean::data::position::Position as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0), <crate::lean::data::position::Position as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0)))]
#[lean(no_red(Repr))]
pub struct DeclarationRange {
    pos: crate::lean::data::position::Position,
    char_utf16: lean_obj::Nat,
    end_pos: crate::lean::data::position::Position,
    end_char_utf16: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.DeclarationRanges")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <DeclarationRanges as DeclarationRangesApi>::mk(<DeclarationRange as crate::derive::Inhabited>::default_value(), <DeclarationRange as crate::derive::Inhabited>::default_value()))]
pub struct DeclarationRanges {
    range: DeclarationRange,
    selection_range: DeclarationRange,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DeclarationLocation;
    pub struct DeclarationRange;
    pub struct DeclarationRanges;
}
