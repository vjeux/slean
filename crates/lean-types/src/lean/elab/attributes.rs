//! Lean module `Lean.Elab.Attributes`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Attribute")]
#[derive(LeanInhabited)]
#[lean(default = <Attribute as AttributeApi>::mk(crate::lean::attributes::AttributeKind::Global, <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub struct Attribute {
    #[lean(scalar = u8)]
    kind: crate::lean::attributes::AttributeKind,
    name: crate::init::prelude::Name,
    stx: crate::init::prelude::Syntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Attribute;
}
