//! Lean module `Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Cegar.EprTemplate")]
pub struct EprTemplate {
    reify_state: crate::lean::meta::tactic::bv_decide::reflect::basic::State,
    quants: lean_obj::LArray<Quant>,
    pred_atoms: crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, PredAtom>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Cegar.EprTemplate.PredAtom")]
pub struct PredAtom {
    #[lean("pred?")]
    pred_q: crate::Option<crate::lean::expr::Expr>,
    pattern: crate::lean::expr::Expr,
    args: lean_obj::LArray<crate::init::core::Sigma<lean_obj::Nat, lean_obj::Obj>>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Cegar.EprTemplate.Quant")]
pub struct Quant {
    fact: crate::lean::meta::tactic::bv_decide::epr::basic::BvQuantifiedFact,
    inst_consts: lean_obj::LArray<crate::lean::expr::Expr>,
    inst_const_atoms: lean_obj::LArray<crate::init::core::Sigma<lean_obj::Nat, lean_obj::Obj>>,
    exprs: lean_obj::LArray<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    >,
    fun_apps: lean_obj::LArray<FunApp>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Cegar.FunModel", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <FunModel as FunModelApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::meta::sym::expr_ptr::ExprPtr, Entry> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::meta::sym::expr_ptr::ExprPtr, Entry>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj>>::nil(); 16]))))))]
pub struct FunModel {
    model: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        Entry,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Cegar.FunModel.Entry", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <Entry as EntryApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>, crate::Prod<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, crate::lean::expr::Expr>> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>, crate::Prod<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, crate::lean::expr::Expr>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>, lean_obj::Obj>>::nil(); 16]))))))]
pub struct Entry {
    map: crate::lean_std::data::hash_map::basic::HashMap<
        lean_obj::LArray<
            crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
        >,
        crate::Prod<
            crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
            crate::lean::expr::Expr,
        >,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarCert")]
pub struct CegarCert {
    lemmas: lean_obj::LArray<CegarHyp>,
    lrat_cert: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarHyp")]
pub struct CegarHyp {
    hyp: crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp,
    tactic_proof: lean_obj::Obj,
    grind_proof: lean_obj::Obj,
    is_normalized: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.BitVecState")]
pub struct BitVecState {
    aig: crate::lean_std::internal::sat::aig::basic::AIG<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    >,
    blast_cache:
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::Cache,
    cnf_cache: crate::lean_std::internal::sat::aig::cnf::State<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.Context")]
pub struct Context {
    goal: crate::lean::expr::MVarId,
    unused_hypotheses: crate::lean_std::data::hash_set::basic::HashSet<
        crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp,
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

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.EprState")]
pub struct EprState {
    inst_sets: crate::Option<crate::lean::meta::tactic::bv_decide::epr::inst_sets::InstSets>,
    template: crate::Option<EprTemplate>,
    introduced: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::tactic::bv_decide::epr::basic::SortId,
        crate::lean::meta::tactic::bv_decide::epr::basic::IntroducedElements,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.CegarM.FunState")]
pub struct FunState {
    congr_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::lean::expr::Expr,
    >,
    current_model: FunModel,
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
    epr_state: EprState,
    preprocess_caches: crate::lean::meta::tactic::grind::bv_decide::types::Caches,
    sat_solver: crate::lean::cadical::basic::Solver,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Cegar.EprTemplate.FunApp")]
pub struct FunApp {
    expr: crate::lean::expr::Expr,
    r#fn: crate::lean::expr::Expr,
    atom: crate::init::core::Sigma<lean_obj::Nat, lean_obj::Obj>,
    pattern: crate::lean::expr::Expr,
    args: lean_obj::LArray<crate::init::core::Sigma<lean_obj::Nat, lean_obj::Obj>>,
    sort: crate::lean::meta::tactic::bv_decide::epr::basic::SortId,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EprTemplate;
    pub struct PredAtom;
    pub struct Quant;
    pub struct FunModel;
    pub struct Entry;
    pub struct CegarCert;
    pub struct CegarHyp;
    pub struct BitVecState;
    pub struct Context;
    pub struct CounterExample;
    pub struct EprState;
    pub struct FunState;
    pub struct State;
    pub struct TheoryState;
    pub struct FunApp;
}
