//! Lean module `Lean.Meta.Tactic.BVDecide.Counterexample`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CounterExample")]
pub struct CounterExample {
    goal: crate::lean::expr::MVarId,
    unused_hypotheses: crate::lean_std::data::hash_set::basic::HashSet<
        crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp,
    >,
    equations: lean_obj::LArray<
        crate::Prod<
            crate::lean::expr::Expr,
            crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
        >,
    >,
    function_atoms: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// `Diagnosis` (private): what `explainCounterExampleQuality`'s explainers read.
#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.Diagnosis"
)]
pub struct Diagnosis {
    uninterpreted_symbols: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    function_symbols: lean_obj::LArray<crate::lean::expr::Expr>,
    function_symbol_set: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    unused_relevant_hypotheses: crate::lean_std::data::hash_set::basic::HashSet<
        crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp,
    >,
    derived_equations:
        lean_obj::LArray<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CounterExample;
    pub struct Diagnosis;
}
