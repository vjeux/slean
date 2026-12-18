//! Lean module `Std.Time.Internal.UnitVal`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "Std.Time.Internal.UnitVal",
    ctor = "Std.Time.Internal.UnitVal.ofInt",
    trivial
)]
#[derive(LeanInhabited, LeanDecidableEq)]
#[lean(default = <UnitVal as UnitValApi>::mk(lean_obj::Int::from_i64(0)))]
#[lean(extra(Inhabited = [&::lean_obj::Obj], DecidableEq = [&::lean_obj::Obj]), no_red(Inhabited))]
pub struct UnitVal {
    val: lean_obj::Int,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct UnitVal;
}
