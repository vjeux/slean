//! Lean module `Lean.Elab.Tactic.VCGen.WPApp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.WPApp")]
pub struct WPApp {
    expr: crate::lean::expr::Expr,
    head: crate::lean::expr::Expr,
    args: lean_obj::LArray<crate::lean::expr::Expr>,
    excess_args: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct WPApp;
}
