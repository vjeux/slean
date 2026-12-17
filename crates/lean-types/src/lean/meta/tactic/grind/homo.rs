//! Lean module `Lean.Meta.Tactic.Grind.Homo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.HomoPredTheorem")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <HomoPredTheorem as HomoPredTheoremApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0)))]
pub struct HomoPredTheorem {
    decl_name: crate::init::prelude::Name,
    arity: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct HomoPredTheorem;
}
