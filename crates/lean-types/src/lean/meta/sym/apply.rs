//! Lean module `Lean.Meta.Sym.Apply`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Sym.ApplyResult")]
pub enum ApplyResult {
    Failed,
    Goals {
        mvar_ids: crate::List<crate::lean::expr::MVarId>,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Sym.BackwardRule")]
pub struct BackwardRule {
    expr: crate::lean::expr::Expr,
    pattern: crate::lean::meta::sym::pattern::Pattern,
    result_pos: crate::List<lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ApplyResult;
    pub struct BackwardRule;
}
