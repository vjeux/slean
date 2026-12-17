//! Lean module `Std.Time.DateTime.WallTime`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Std.Time.WallTime",
    ctor = "_private.Std.Time.DateTime.WallTime.0.Std.Time.WallTime.mk",
    trivial
)]
#[derive(LeanRepr)]
#[lean(reprfield = "val", get = val, inst = "Std.Time.instReprDuration_1")]
pub struct WallTime {
    val: crate::lean_std::time::duration::Duration,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct WallTime;
}
