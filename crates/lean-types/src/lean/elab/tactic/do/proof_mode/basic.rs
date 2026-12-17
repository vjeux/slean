//! Lean module `Lean.Elab.Tactic.Do.ProofMode.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.ProofMode.MStartResult")]
pub struct MStartResult {
    goal: crate::lean::elab::tactic::r#do::proof_mode::m_goal::MGoal,
    #[lean("proof?")]
    proof_q: crate::Option<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MStartResult;
}
