//! Lean module `Lake.Util.Date`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.Date")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq, LeanOrd)]
#[lean(borrowed(Repr))]
#[lean(default = <Date as DateApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct Date {
    year: lean_obj::Nat,
    month: lean_obj::Nat,
    day: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Date;
}
