//! Lean module `Lean.Compiler.LCNF.WithPtrEq`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Compiler.LCNF.WithPtrEq.0.Lean.Compiler.LCNF.WithPtrEq.Context"
)]
pub struct Context {
    root_type: crate::lean::expr::Expr,
    #[lean("field?")]
    field_q:
        crate::Option<crate::Prod<crate::init::prelude::Name, crate::lean::message::MessageData>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
}
