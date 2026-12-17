//! Lean module `Lean.Meta.Tactic.Grind.MarkNestedSubsingletons`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum(
    "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.ProofOrDecidableResult"
)]
pub enum ProofOrDecidableResult {
    No,
    Proof { r#type: crate::lean::expr::Expr },
    Decidable { p: crate::lean::expr::Expr },
}

#[lean_obj::lean_enum(
    "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.QuickResult"
)]
pub enum QuickResult {
    No,
    Proof,
    Decidable,
    Undef,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ProofOrDecidableResult;
}
