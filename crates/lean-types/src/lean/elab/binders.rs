//! Lean module `Lean.Elab.Binders`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.BinderView")]
pub struct BinderView {
    r#ref: crate::init::prelude::Syntax,
    id: crate::init::prelude::Syntax,
    r#type: crate::init::prelude::Syntax,
    #[lean(scalar = u8)]
    bi: crate::lean::expr::BinderInfo,
}

#[lean_obj::lean_struct("Lean.Elab.Term.FunBinders.State")]
pub struct State {
    fvars: lean_obj::LArray<crate::lean::expr::Expr>,
    lctx: crate::lean::local_context::LocalContext,
    local_insts: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    #[lean("expectedType?")]
    expected_type_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.LetConfig")]
pub struct LetConfig {
    nondep: bool,
    used_only: bool,
    zeta: bool,
    postpone_value: bool,
    generalize: bool,
    #[lean("eq?")]
    eq_q: crate::Option<crate::init::prelude::TSyntax>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.LetIdDeclView")]
pub struct LetIdDeclView {
    id: crate::init::prelude::Syntax,
    binders: lean_obj::LArray<crate::init::prelude::Syntax>,
    r#type: crate::init::prelude::Syntax,
    value: crate::init::prelude::Syntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BinderView;
    pub struct State;
    pub struct LetConfig;
    pub struct LetIdDeclView;
}
