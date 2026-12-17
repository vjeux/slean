//! Lean module `Lean.Meta.Tactic.Generalize`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.GeneralizeArg")]
#[derive(LeanInhabited)]
#[lean(default = <GeneralizeArg as GeneralizeArgApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none()))]
pub struct GeneralizeArg {
    expr: crate::lean::expr::Expr,
    #[lean("xName?")]
    x_name_q: crate::Option<crate::init::prelude::Name>,
    #[lean("hName?")]
    h_name_q: crate::Option<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct GeneralizeArg;
}
