//! Lean module `Lean.Meta.Sym.Arith.Poly`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Grind.CommRing.SPolResult")]
pub struct SPolResult {
    spol: crate::init::grind::ring::comm_solver::Poly,
    #[lean("k₁")]
    k1: lean_obj::Int,
    #[lean("m₁")]
    m1: crate::init::grind::ring::comm_solver::Mon,
    #[lean("k₂")]
    k2: lean_obj::Int,
    #[lean("m₂")]
    m2: crate::init::grind::ring::comm_solver::Mon,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SPolResult;
}
