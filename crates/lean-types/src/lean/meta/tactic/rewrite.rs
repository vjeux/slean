//! Lean module `Lean.Meta.Tactic.Rewrite`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.RewriteResult")]
pub struct RewriteResult {
    e_new: crate::lean::expr::Expr,
    eq_proof: crate::lean::expr::Expr,
    mvar_ids: crate::List<crate::lean::expr::MVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RewriteResult;
}
