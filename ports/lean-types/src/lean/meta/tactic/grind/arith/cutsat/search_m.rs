//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat.SearchM`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.Case")]
#[derive(LeanInhabited)]
#[lean(default = <Case as CaseApi>::mk(<CaseKind as crate::derive::Inhabited>::default_value(), <crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::lean::meta::tactic::grind::arith::cutsat::types::State as crate::derive::Inhabited>::default_value()))]
pub struct Case {
    kind: CaseKind,
    fvar_id: crate::lean::expr::FVarId,
    saved: crate::lean::meta::tactic::grind::arith::cutsat::types::State,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.CaseKind")]
#[derive(LeanInhabited)]
#[lean(default = <CaseKind as CaseKindApi>::cooper(<crate::lean::meta::tactic::grind::arith::cutsat::types::CooperSplitPred as crate::lean::meta::tactic::grind::arith::cutsat::types::CooperSplitPredApi>::mk(false, <crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstr as crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstrApi>::mk(<crate::init::data::int::linear::Poly as crate::init::data::int::linear::PolyApi>::num(lean_obj::Int::from_i64(0)), <crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstrProof as crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstrProofApi>::core(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none()), <crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstr as crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstrApi>::mk(<crate::init::data::int::linear::Poly as crate::init::data::int::linear::PolyApi>::num(lean_obj::Int::from_i64(0)), <crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstrProof as crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstrProofApi>::core(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none()), <crate::Option<crate::lean::meta::tactic::grind::arith::cutsat::types::DvdCnstr> as crate::OptionApi<_>>::none()), <lean_obj::LArray<crate::Prod<crate::lean::expr::FVarId, crate::lean::meta::tactic::grind::arith::cutsat::types::UnsatProof>>>::new(), <crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::expr::FVarId, lean_obj::Obj>>::leaf())))))]
pub enum CaseKind {
    Diseq {
        d: crate::lean::meta::tactic::grind::arith::cutsat::types::DiseqCnstr,
    },
    Cooper {
        s: crate::lean::meta::tactic::grind::arith::cutsat::types::CooperSplitPred,
        hs: lean_obj::LArray<
            crate::Prod<
                crate::lean::expr::FVarId,
                crate::lean::meta::tactic::grind::arith::cutsat::types::UnsatProof,
            >,
        >,
        dec_vars: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    },
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.Search.Kind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::meta::tactic::grind::arith::cutsat::search_m::Kind::Rat)]
pub enum Kind {
    Rat,
    Int,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.Search.State")]
pub struct State {
    cases: lean_obj::Obj,
    precise: bool,
    dec_vars: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    steps: lean_obj::Nat,
    #[lean("reorderRequest?")]
    reorder_request_q: crate::Option<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Case;
    pub struct CaseKind;
    pub struct State;
}
