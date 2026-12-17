//! Lean module `Std.Time.Time.PlainTime`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.PlainTime")]
#[derive(LeanRepr)]
#[lean(borrowed(Repr))]
#[lean(reprfield = "hour", get = hour, inst = "Std.Time.Hour.instReprOrdinal")]
#[lean(reprfield = "minute", get = minute, inst = "Std.Time.Minute.instReprOrdinal")]
#[lean(reprfield = "second", get = second, inst = "Std.Time.Second.instReprOrdinal true")]
#[lean(reprfield = "nanosecond", get = nanosecond, inst = "Std.Time.Nanosecond.instReprOrdinal")]
pub struct PlainTime {
    hour: lean_obj::Obj,
    minute: lean_obj::Obj,
    second: lean_obj::Obj,
    nanosecond: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PlainTime;
}
