//! Lean module `Lean.Meta.Tactic.FVarSubst`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.FVarSubst", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <FVarSubst as FVarSubstApi>::mk(<crate::lean::data::assoc_list::AssocList<crate::lean::expr::FVarId, crate::lean::expr::Expr> as crate::lean::data::assoc_list::AssocListApi<crate::lean::expr::FVarId, crate::lean::expr::Expr>>::nil()))]
pub struct FVarSubst {
    map: crate::lean::data::assoc_list::AssocList<
        crate::lean::expr::FVarId,
        crate::lean::expr::Expr,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FVarSubst;
}
