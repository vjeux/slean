//! Lean module `Lean.Elab.Tactic.Grind.Norm`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.Elab.Tactic.Grind.Norm.0.Lean.Elab.Tactic.NormMode")]
pub enum NormMode {
    Legacy,
    Sym,
    Check,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
