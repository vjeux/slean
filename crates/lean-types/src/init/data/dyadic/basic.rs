//! Lean module `Init.Data.Dyadic.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Dyadic")]
#[derive(LeanDecidableEq)]
#[lean(skip(Elim))]
pub enum Dyadic {
    Zero,
    OfOdd { n: lean_obj::Int, k: lean_obj::Int },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Dyadic;
}
