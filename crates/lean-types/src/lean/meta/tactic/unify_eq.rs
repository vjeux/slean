//! Lean module `Lean.Meta.Tactic.UnifyEq`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.UnifyEqResult")]
pub struct UnifyEqResult {
    mvar_id: crate::lean::expr::MVarId,
    subst: crate::lean::meta::tactic::f_var_subst::FVarSubst,
    num_new_eqs: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct UnifyEqResult;
}
