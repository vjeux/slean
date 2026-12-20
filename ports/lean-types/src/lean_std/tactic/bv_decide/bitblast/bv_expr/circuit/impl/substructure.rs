//! Lean module `Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Std.Tactic.BVDecide.BVLogicalExpr.Cache")]
pub struct Cache {
    exprs: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache,
    map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
        crate::lean_std::internal::sat::aig::basic::Fanin,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cache;
}
