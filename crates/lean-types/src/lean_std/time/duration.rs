//! Lean module `Std.Time.Duration`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.Duration")]
#[derive(LeanRepr)]
#[lean(reprfield = "second", get = second, inst = "Std.Time.Second.instReprOffset")]
#[lean(reprfield = "nano", get = nano, inst = "Std.Time.Nanosecond.instReprSpan")]
#[lean(reprfield = "proof")]
pub struct Duration {
    second: crate::lean_std::time::internal::unit_val::UnitVal,
    nano: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Duration;
}
