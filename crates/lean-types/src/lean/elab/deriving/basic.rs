//! Lean module `Lean.Elab.Deriving.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.DerivingClassView")]
pub struct DerivingClassView {
    r#ref: crate::init::prelude::Syntax,
    has_expose: bool,
    cls: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("_private.Lean.Elab.Deriving.Basic.0.Lean.Elab.Term.MkInstResult")]
pub struct MkInstResult {
    inst_type: crate::lean::expr::Expr,
    inst_val: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DerivingClassView;
    pub struct MkInstResult;
}
