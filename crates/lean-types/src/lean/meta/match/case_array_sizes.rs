//! Lean module `Lean.Meta.Match.CaseArraySizes`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.CaseArraySizesSubgoal")]
#[derive(LeanInhabited)]
#[lean(default = <CaseArraySizesSubgoal as CaseArraySizesSubgoalApi>::mk(<crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value(), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), <crate::lean::meta::tactic::f_var_subst::FVarSubst as crate::lean::meta::tactic::f_var_subst::FVarSubstApi>::mk(<crate::lean::data::assoc_list::AssocList<crate::lean::expr::FVarId, crate::lean::expr::Expr> as crate::lean::data::assoc_list::AssocListApi<crate::lean::expr::FVarId, crate::lean::expr::Expr>>::nil())))]
pub struct CaseArraySizesSubgoal {
    mvar_id: crate::lean::expr::MVarId,
    elems: lean_obj::LArray<crate::lean::expr::FVarId>,
    diseqs: lean_obj::LArray<crate::lean::expr::FVarId>,
    subst: crate::lean::meta::tactic::f_var_subst::FVarSubst,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CaseArraySizesSubgoal;
}
