//! Lean module `Lean.Elab.DeclModifiers`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.ComputeKind")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::elab::decl_modifiers::ComputeKind::Regular)]
pub enum ComputeKind {
    Regular,
    Meta,
    Noncomputable,
}

#[lean_obj::lean_struct("Lean.Elab.ExpandDeclIdResult")]
pub struct ExpandDeclIdResult {
    short_name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
    level_names: crate::List<crate::init::prelude::Name>,
    #[lean("docString?")]
    doc_string_q: crate::Option<crate::init::prelude::TSyntax>,
}

#[lean_obj::lean_struct("Lean.Elab.Modifiers")]
#[derive(LeanInhabited)]
#[lean(default = <Modifiers as ModifiersApi>::mk(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none(), crate::lean::elab::decl_modifiers::Visibility::Regular, false, crate::lean::elab::decl_modifiers::ComputeKind::Regular, crate::lean::elab::decl_modifiers::RecKind::Default, false, lean_obj::LArray::from_vec(vec![])))]
pub struct Modifiers {
    stx: crate::init::prelude::TSyntax,
    #[lean("docString?")]
    doc_string_q: crate::Option<crate::init::prelude::TSyntax>,
    #[lean(scalar = u8)]
    visibility: Visibility,
    is_protected: bool,
    #[lean(scalar = u8)]
    compute_kind: ComputeKind,
    #[lean(scalar = u8)]
    rec_kind: RecKind,
    is_unsafe: bool,
    attrs: lean_obj::LArray<crate::lean::elab::attributes::Attribute>,
}

#[lean_obj::lean_enum("Lean.Elab.RecKind")]
#[derive(LeanInhabited)]
#[lean(default = crate::lean::elab::decl_modifiers::RecKind::Partial)]
pub enum RecKind {
    Partial,
    Nonrec,
    Default,
}

#[lean_obj::lean_enum("Lean.Elab.Visibility")]
#[derive(LeanInhabited)]
#[lean(default = crate::lean::elab::decl_modifiers::Visibility::Regular)]
pub enum Visibility {
    Regular,
    Private,
    Public,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExpandDeclIdResult;
    pub struct Modifiers;
}
