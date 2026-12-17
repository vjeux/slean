//! Lean module `Lean.Elab.BuiltinDo.For`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Do.ForInApp")]
pub struct ForInApp {
    xs: crate::lean::expr::Expr,
    init: crate::lean::expr::Expr,
    body: crate::lean::expr::Expr,
    #[lean("σ")]
    u3c3: crate::lean::expr::Expr,
    state_pat: crate::init::prelude::TSyntax,
    erased_mut_vars: lean_obj::LArray<crate::lean::elab::r#do::basic::MutVar>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ForInApp;
}
