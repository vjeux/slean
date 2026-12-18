//! Lean module `Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.BitVecSolverState")]
pub struct BitVecSolverState {
    bitvec_state: crate::lean::meta::tactic::bv_decide::prover::cegar::basic::BitVecState,
    sat_solver: crate::lean::cadical::basic::Solver,
    solver_time_budget_ms: lean_obj::Nat,
    assumptions: lean_obj::LArray<lean_obj::LArray<crate::Prod<lean_obj::Nat, crate::Boxed<bool>>>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BitVecSolverState;
}
