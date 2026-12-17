//! Lean module `Std.Time.Date.Unit.Year`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Time.Year.Era")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::lean_std::time::date::unit::year::Era::Bce)]
pub enum Era {
    Bce,
    Ce,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
