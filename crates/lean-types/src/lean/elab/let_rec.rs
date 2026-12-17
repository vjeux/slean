//! Lean module `Lean.Elab.LetRec`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.LetRecDeclView")]
pub struct LetRecDeclView {
    r#ref: crate::init::prelude::Syntax,
    attrs: lean_obj::LArray<crate::lean::elab::attributes::Attribute>,
    short_decl_name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
    #[lean("parentName?")]
    parent_name_q: crate::Option<crate::init::prelude::Name>,
    binder_ids: lean_obj::LArray<crate::init::prelude::Syntax>,
    binders: crate::init::prelude::Syntax,
    r#type: crate::lean::expr::Expr,
    mvar: crate::lean::expr::Expr,
    val_stx: crate::init::prelude::Syntax,
    termination: crate::lean::elab::pre_definition::termination_hint::TerminationHints,
    #[lean("docString?")]
    doc_string_q: crate::Option<crate::init::prelude::TSyntax>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.LetRecView")]
pub struct LetRecView {
    decls: lean_obj::LArray<LetRecDeclView>,
    body: crate::init::prelude::Syntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LetRecDeclView;
    pub struct LetRecView;
}
