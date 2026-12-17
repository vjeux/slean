//! Lean module `Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarCert")]
pub struct CegarCert {
    lemmas: lean_obj::LArray<CegarHyp>,
    lrat_cert: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarHyp")]
pub struct CegarHyp {
    hyp: crate::lean::meta::tactic::bv_decide::normalize::basic::Hyp,
    tactic_proof: lean_obj::Obj,
    grind_proof: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.BitVecState")]
pub struct BitVecState {
    aig: crate::lean_std::sat::aig::basic::AIG<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    >,
    blast_cache:
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache,
    cnf_cache: crate::lean_std::sat::aig::cnf::State<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.Context")]
pub struct Context {
    goal: crate::lean::expr::MVarId,
    unused_hypotheses: crate::lean_std::data::hash_set::basic::HashSet<
        crate::lean::meta::tactic::bv_decide::normalize::basic::Hyp,
    >,
    tactic_context: crate::lean::meta::tactic::bv_decide::tactic_context::TacticContext,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.CounterExample")]
pub struct CounterExample {
    expr_cex: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::Expr,
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
    >,
    atom_cex: crate::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.FunState", trivial)]
pub struct FunState {
    congr_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::lean::expr::Expr,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.State")]
pub struct State {
    sat_expr: crate::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogical,
    hyp_queue: lean_obj::LArray<CegarHyp>,
    used_hyps: lean_obj::LArray<CegarHyp>,
    did_change: bool,
    theory_state: TheoryState,
    solver_time_budget_ms: lean_obj::Nat,
    round_budget: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.TheoryState")]
pub struct TheoryState {
    fun_state: FunState,
    bitvec_state: BitVecState,
    preprocess_caches: crate::lean::meta::tactic::grind::bv_decide::types::Caches,
    sat_solver: crate::lean::cadical::basic::Solver,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CegarCert;
    pub struct CegarHyp;
    pub struct BitVecState;
    pub struct Context;
    pub struct CounterExample;
    pub struct FunState;
    pub struct State;
    pub struct TheoryState;
}
