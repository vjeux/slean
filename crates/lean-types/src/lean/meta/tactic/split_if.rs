//! Lean module `Lean.Meta.Tactic.SplitIf`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.FindSplitImpl.Context")]
pub struct Context {
    exception_set: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    #[lean(scalar = u8)]
    kind: SplitKind,
}

#[lean_obj::lean_enum("Lean.Meta.SplitKind")]
pub enum SplitKind {
    Ite,
    Match,
    Both,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
}
