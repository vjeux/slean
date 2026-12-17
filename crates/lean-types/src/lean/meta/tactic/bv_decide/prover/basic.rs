//! Lean module `Lean.Meta.Tactic.BVDecide.Prover.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.ReflectionResult")]
pub struct ReflectionResult {
    sat_expr: crate::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogical,
    unused_hypotheses: crate::lean_std::data::hash_set::basic::HashSet<
        crate::lean::meta::tactic::bv_decide::normalize::basic::Hyp,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ReflectionResult;
}
