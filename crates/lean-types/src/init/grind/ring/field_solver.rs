//! Lean module `Init.Grind.Ring.FieldSolver`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Grind.CommRing.PolyQ")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <PolyQ as PolyQApi>::mk(<crate::init::grind::ring::comm_solver::Poly as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0)))]
pub struct PolyQ {
    num: crate::init::grind::ring::comm_solver::Poly,
    den: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PolyQ;
}
