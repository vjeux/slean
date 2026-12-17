//! Lean module `Lean.Meta.Tactic.Induction`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.AltVarNames")]
#[derive(LeanInhabited)]
#[lean(default = <AltVarNames as AltVarNamesApi>::mk(false, <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil()))]
pub struct AltVarNames {
    explicit: bool,
    var_names: crate::List<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Meta.InductionSubgoal")]
#[derive(LeanInhabited)]
#[lean(default = <InductionSubgoal as InductionSubgoalApi>::mk(<crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value(), lean_obj::LArray::from_vec(vec![]), <crate::lean::meta::tactic::f_var_subst::FVarSubst as crate::lean::meta::tactic::f_var_subst::FVarSubstApi>::mk(<crate::lean::data::assoc_list::AssocList<crate::lean::expr::FVarId, crate::lean::expr::Expr> as crate::lean::data::assoc_list::AssocListApi<crate::lean::expr::FVarId, crate::lean::expr::Expr>>::nil())))]
pub struct InductionSubgoal {
    mvar_id: crate::lean::expr::MVarId,
    fields: lean_obj::LArray<crate::lean::expr::Expr>,
    subst: crate::lean::meta::tactic::f_var_subst::FVarSubst,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AltVarNames;
    pub struct InductionSubgoal;
}
