//! Lean module `Lean.Meta.Tactic.Cases`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.ByCasesSubgoal")]
pub struct ByCasesSubgoal {
    mvar_id: crate::lean::expr::MVarId,
    fvar_id: crate::lean::expr::FVarId,
}

#[lean_obj::lean_struct("Lean.Meta.CasesSubgoal")]
pub struct CasesSubgoal {
    to_induction_subgoal: crate::lean::meta::tactic::induction::InductionSubgoal,
    ctor_name: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Meta.GeneralizeIndicesSubgoal")]
pub struct GeneralizeIndicesSubgoal {
    mvar_id: crate::lean::expr::MVarId,
    indices_f_var_ids: lean_obj::LArray<crate::lean::expr::FVarId>,
    fvar_id: crate::lean::expr::FVarId,
    num_eqs: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ByCasesSubgoal;
    pub struct CasesSubgoal;
    pub struct GeneralizeIndicesSubgoal;
}
