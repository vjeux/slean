//! Lean module `Lean.PrettyPrinter.Delaborator.SubExpr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PrettyPrinter.Delaborator.SubExpr.HoleIterator")]
#[derive(LeanInhabited)]
#[lean(default = <HoleIterator as HoleIteratorApi>::mk(lean_obj::Nat::from_u64(2), lean_obj::Nat::from_u64(4)))]
pub struct HoleIterator {
    curr: lean_obj::Nat,
    top: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct HoleIterator;
}
