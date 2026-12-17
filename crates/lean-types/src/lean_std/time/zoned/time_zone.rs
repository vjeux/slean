//! Lean module `Std.Time.Zoned.TimeZone`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.TimeZone")]
#[derive(LeanRepr, LeanDecidableEq)]
pub struct TimeZone {
    offset: Offset,
    name: lean_obj::LString,
    abbreviation: lean_obj::LString,
    #[lean("isDST")]
    is_dst: bool,
}

#[lean_obj::lean_struct(
    "Std.Time.TimeZone.Offset",
    ctor = "Std.Time.TimeZone.Offset.ofSeconds",
    trivial
)]
#[derive(LeanRepr, LeanDecidableEq)]
#[lean(reprfield = "second", get = second, inst = "Std.Time.Second.instReprOffset")]
#[lean(borrowed(Repr))]
pub struct Offset {
    second: crate::lean_std::time::internal::unit_val::UnitVal,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TimeZone;
    pub struct Offset;
}
