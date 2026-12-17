//! Lean module `Lean.Meta.Tactic.Assert`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.AssertAfterResult")]
pub struct AssertAfterResult {
    fvar_id: crate::lean::expr::FVarId,
    mvar_id: crate::lean::expr::MVarId,
    subst: crate::lean::meta::tactic::f_var_subst::FVarSubst,
}

#[lean_obj::lean_struct("Lean.Meta.Hypothesis")]
pub struct Hypothesis {
    user_name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    value: crate::lean::expr::Expr,
    #[lean(scalar = u8)]
    binder_info: crate::lean::expr::BinderInfo,
    #[lean(scalar = u8)]
    kind: crate::lean::local_context::LocalDeclKind,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AssertAfterResult;
    pub struct Hypothesis;
}
