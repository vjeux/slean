//! Lean module `Lean.Elab.PreDefinition.PartialFixpoint.Eqns`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.PartialFixpoint.EqnInfo")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo as crate::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <lean_obj::LArray<crate::init::prelude::Name>>::new(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::elab::pre_definition::fixed_params::FixedParamPerms as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::Boxed<crate::lean::elab::pre_definition::termination_hint::PartialFixpointType>>>::new()))]
pub struct EqnInfo {
    decl_name: crate::init::prelude::Name,
    level_params: crate::List<crate::init::prelude::Name>,
    r#type: crate::lean::expr::Expr,
    value: crate::lean::expr::Expr,
    decl_names: lean_obj::LArray<crate::init::prelude::Name>,
    decl_name_non_rec: crate::init::prelude::Name,
    fixed_param_perms: crate::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    fixpoint_type: lean_obj::LArray<
        crate::Boxed<crate::lean::elab::pre_definition::termination_hint::PartialFixpointType>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EqnInfo;
}
