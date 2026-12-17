//! Lean module `Lean.Meta.Tactic.Grind.Arith.Linear.SearchM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.Case")]
#[derive(LeanInhabited)]
#[lean(default = <Case as CaseApi>::mk(<crate::lean::meta::tactic::grind::arith::linear::types::DiseqCnstr as crate::lean::meta::tactic::grind::arith::linear::types::DiseqCnstrApi>::mk(<crate::init::grind::ordered::linarith::Poly as crate::init::grind::ordered::linarith::PolyApi>::nil(), <crate::lean::meta::tactic::grind::arith::linear::types::DiseqCnstrProof as crate::lean::meta::tactic::grind::arith::linear::types::DiseqCnstrProofApi>::core(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::init::grind::ordered::linarith::Expr as crate::init::grind::ordered::linarith::ExprApi>::zero(), <crate::init::grind::ordered::linarith::Expr as crate::init::grind::ordered::linarith::ExprApi>::zero())), <crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::lean::meta::tactic::grind::arith::linear::types::Struct as crate::derive::Inhabited>::default_value()))]
pub struct Case {
    c: crate::lean::meta::tactic::grind::arith::linear::types::DiseqCnstr,
    fvar_id: crate::lean::expr::FVarId,
    saved: crate::lean::meta::tactic::grind::arith::linear::types::Struct,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.Search.State")]
pub struct State {
    cases: lean_obj::Obj,
    dec_vars: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Case;
    pub struct State;
}
