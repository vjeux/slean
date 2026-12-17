//! Lean module `Lean.Linter.Extra.UnusedDecidableInType`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.Parameter"
)]
pub struct Parameter {
    #[lean("fvar?")]
    fvar_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("type?")]
    type_q: crate::Option<crate::lean::expr::Expr>,
    idx: lean_obj::Nat,
    appears_in_type_proof: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Parameter;
}
