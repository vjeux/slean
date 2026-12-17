//! Lean module `Lean.Meta.Tactic.Grind.AC.Eq`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.EqData")]
pub struct EqData {
    e: crate::lean::expr::Expr,
    r: crate::init::grind::ac::Expr,
    c: crate::lean::meta::tactic::grind::ac::types::EqCnstr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EqData;
}
