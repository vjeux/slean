//! Lean module `Lean.SubExpr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.SubExpr")]
#[derive(LeanInhabited)]
#[lean(default = <SubExpr as SubExprApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(1)))]
pub struct SubExpr {
    expr: crate::lean::expr::Expr,
    pos: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.SubExpr.GoalLocation")]
#[derive(LeanToJson, LeanFromJson)]
pub enum GoalLocation {
    Hyp(crate::lean::expr::FVarId),
    HypType(crate::lean::expr::FVarId, lean_obj::Nat),
    HypValue(crate::lean::expr::FVarId, lean_obj::Nat),
    Target(lean_obj::Nat),
}

#[lean_obj::lean_struct("Lean.SubExpr.GoalsLocation")]
#[derive(LeanToJson, LeanFromJson)]
pub struct GoalsLocation {
    mvar_id: crate::lean::expr::MVarId,
    loc: GoalLocation,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SubExpr;
    pub struct GoalLocation;
    pub struct GoalsLocation;
}
