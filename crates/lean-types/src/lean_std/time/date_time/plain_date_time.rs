//! Lean module `Std.Time.DateTime.PlainDateTime`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.PlainDateTime")]
#[derive(LeanRepr)]
pub struct PlainDateTime {
    date: crate::lean_std::time::date::plain_date::PlainDate,
    time: crate::lean_std::time::time::plain_time::PlainTime,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PlainDateTime;
}
