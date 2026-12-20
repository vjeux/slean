//! Lean module `Lean.Elab.Tactic.Induction`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.ElimApp.Alt")]
#[derive(LeanInhabited)]
#[lean(default = <Alt as AltApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::meta::tactic::elim_info::ElimAltInfo as crate::derive::Inhabited>::default_value(), <crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value()))]
pub struct Alt {
    name: crate::init::prelude::Name,
    info: crate::lean::meta::tactic::elim_info::ElimAltInfo,
    mvar_id: crate::lean::expr::MVarId,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.ElimApp.Result")]
pub struct ElimAppResult {
    elim_app: crate::lean::expr::Expr,
    elim_args: lean_obj::LArray<crate::lean::expr::Expr>,
    motive: crate::lean::expr::MVarId,
    alts: lean_obj::LArray<Alt>,
    others: lean_obj::LArray<crate::lean::expr::MVarId>,
    complex_args: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.ElimTargetView")]
pub struct ElimTargetView {
    #[lean("hIdent?")]
    h_ident_q: crate::Option<crate::init::prelude::TSyntax>,
    term: crate::init::prelude::Syntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Alt;
    pub struct Result;
    pub struct ElimTargetView;
    pub struct ElimAppResult;
}
