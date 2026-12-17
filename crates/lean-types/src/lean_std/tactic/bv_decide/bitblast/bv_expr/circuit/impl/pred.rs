//! Lean module `Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Pred`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Tactic.BVDecide.Return")]
pub struct Return {
    result: lean_obj::Obj,
    cache: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Return;
}
