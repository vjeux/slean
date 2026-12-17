//! Lean module `Lean.Meta.Match.MatcherApp.Transform`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.MatcherApp.TransformAltFVars")]
pub struct TransformAltFVars {
    args: lean_obj::LArray<crate::lean::expr::Expr>,
    fields: lean_obj::LArray<crate::lean::expr::Expr>,
    overlaps: lean_obj::LArray<crate::lean::expr::Expr>,
    discr_eqs: lean_obj::LArray<crate::lean::expr::Expr>,
    extra_eqs: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TransformAltFVars;
}
