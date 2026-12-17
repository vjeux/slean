//! Lean module `Lean.Meta.WHNF`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.ReduceMatcherResult")]
pub enum ReduceMatcherResult {
    Reduced { val: crate::lean::expr::Expr },
    Stuck { val: crate::lean::expr::Expr },
    NotMatcher,
    PartialApp,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ReduceMatcherResult;
}
