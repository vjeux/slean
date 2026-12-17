//! Lean module `Lean.Elab.Tactic.Guard`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.GuardExpr.MatchKind")]
#[lean(borrowed(Elim))]
pub enum MatchKind {
    Syntactic,
    DefEq {
        #[lean(scalar = u8)]
        red: crate::init::meta_types::TransparencyMode,
    },
    AlphaEq,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MatchKind;
}
