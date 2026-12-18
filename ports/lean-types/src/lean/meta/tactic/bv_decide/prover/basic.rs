//! Lean module `Lean.Meta.Tactic.BVDecide.Prover.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.ReflectionResult")]
pub struct ReflectionResult {
    bv_expr: crate::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::BoolExpr<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred,
    >,
    prove_false: lean_obj::Obj,
    unused_hypotheses: crate::lean_std::data::hash_set::basic::HashSet<
        crate::lean::meta::tactic::bv_decide::normalize::basic::Hyp,
    >,
    expr: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ReflectionResult;
}
