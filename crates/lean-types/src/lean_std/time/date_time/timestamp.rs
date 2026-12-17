//! Lean module `Std.Time.DateTime.Timestamp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Std.Time.Timestamp",
    ctor = "_private.Std.Time.DateTime.Timestamp.0.Std.Time.Timestamp.mk",
    trivial
)]
#[derive(LeanRepr)]
#[lean(reprfield = "val", get = val, inst = "Std.Time.instReprDuration_1")]
pub struct Timestamp {
    val: crate::lean_std::time::duration::Duration,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Timestamp;
}
