//! Lean module `Lean.Data.FuzzyMatching`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.FuzzyMatching.CharRole")]
#[derive(LeanInhabited)]
#[lean(default = crate::lean::data::fuzzy_matching::CharRole::Head)]
pub enum CharRole {
    Head,
    Tail,
    Separator,
}

#[lean_obj::lean_enum("Lean.FuzzyMatching.CharType")]
pub enum CharType {
    Lower,
    Upper,
    Separator,
}

/// `_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score`, represented by its field `inner`.
pub type Score = u16;

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
