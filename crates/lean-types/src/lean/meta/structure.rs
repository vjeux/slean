//! Lean module `Lean.Meta.Structure`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.StructProjDecl")]
pub struct StructProjDecl {
    r#ref: crate::init::prelude::Syntax,
    proj_name: crate::init::prelude::Name,
    param_info_overrides: crate::List<crate::Option<crate::Boxed<crate::lean::expr::BinderInfo>>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct StructProjDecl;
}
