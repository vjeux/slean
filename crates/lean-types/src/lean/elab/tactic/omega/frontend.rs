//! Lean module `Lean.Elab.Tactic.Omega.Frontend`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Omega.MetaProblem")]
pub struct MetaProblem {
    problem: crate::lean::elab::tactic::omega::core::Problem,
    facts: crate::List<crate::lean::expr::Expr>,
    disjunctions: crate::List<crate::lean::expr::Expr>,
    processed_facts: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MetaProblem;
}
