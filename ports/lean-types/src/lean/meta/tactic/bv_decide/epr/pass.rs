//! Lean module `Lean.Meta.Tactic.BVDecide.EPR.Pass`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.EPR.Pass.0.Lean.Meta.Tactic.BVDecide.EPR.SortCandidate"
)]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <SortCandidate as SortCandidateApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), lean_obj::LArray::from_vec(vec![])))]
pub struct SortCandidate {
    r#type: crate::lean::expr::Expr,
    level: crate::lean::level::Level,
    elements: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SortCandidate;
}
