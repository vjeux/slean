//! Lean module `Lean.Meta.Tactic.Grind.Arith.CommRing.SafePoly`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.SimpResult")]
pub struct SimpResult {
    p: crate::init::grind::ring::comm_solver::Poly,
    #[lean("k₁")]
    k1: lean_obj::Int,
    #[lean("k₂")]
    k2: lean_obj::Int,
    #[lean("m₂")]
    m2: crate::init::grind::ring::comm_solver::Mon,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SimpResult;
}
