//! Lean module `Lean.Elab.PreDefinition.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.PreDefinition")]
#[derive(LeanInhabited)]
#[lean(default = <PreDefinition as PreDefinitionApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::elab::def_view::DefKind as crate::derive::Inhabited>::default_value(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <crate::lean::elab::decl_modifiers::Modifiers as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::elab::pre_definition::termination_hint::TerminationHints as crate::derive::Inhabited>::default_value()))]
pub struct PreDefinition {
    r#ref: crate::init::prelude::Syntax,
    #[lean(scalar = u8)]
    kind: crate::lean::elab::def_view::DefKind,
    level_params: crate::List<crate::init::prelude::Name>,
    modifiers: crate::lean::elab::decl_modifiers::Modifiers,
    decl_name: crate::init::prelude::Name,
    binders: crate::init::prelude::Syntax,
    num_section_vars: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
    value: crate::lean::expr::Expr,
    termination: crate::lean::elab::pre_definition::termination_hint::TerminationHints,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PreDefinition;
}
