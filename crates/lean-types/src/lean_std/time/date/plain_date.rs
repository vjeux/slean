//! Lean module `Std.Time.Date.PlainDate`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.PlainDate")]
#[derive(LeanRepr)]
#[lean(borrowed(Repr))]
#[lean(reprfield = "year", get = year)]
#[lean(reprfield = "month", get = month, inst = "Std.Time.Month.instReprOrdinal")]
#[lean(reprfield = "day", get = day, inst = "Std.Time.Day.instReprOrdinal")]
#[lean(reprfield = "valid")]
pub struct PlainDate {
    year: lean_obj::Int,
    month: lean_obj::Obj,
    day: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PlainDate;
}
