//! Lean module `Lean.Compiler.LCNF.JoinPoints`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.JoinPointCommonArgs.AnalysisCtx", trivial)]
pub struct AnalysisCtx {
    jp_scopes: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.JoinPointCommonArgs.AnalysisState", trivial)]
pub struct AnalysisState {
    jp_jmp_args: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.JoinPointContextExtender.ExtendContext")]
pub struct ExtendContext {
    #[lean("currentJp?")]
    current_jp_q: crate::Option<crate::lean::expr::FVarId>,
    candidates: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.JoinPointContextExtender.ExtendState", trivial)]
pub struct ExtendState {
    fvar_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        crate::lean_std::data::hash_map::basic::HashMap<
            crate::lean::expr::FVarId,
            crate::lean::compiler::lcnf::basic::Param,
        >,
    >,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.JoinPointFinder.CandidateInfo")]
#[derive(LeanInhabited)]
#[lean(default = <CandidateInfo as CandidateInfoApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))))))]
pub struct CandidateInfo {
    arity: lean_obj::Nat,
    associated: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.JoinPointFinder.FindCtx")]
pub struct FindCtx {
    definition_depth: lean_obj::Nat,
    scope: lean_obj::Obj,
    current_function: crate::Option<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.JoinPointFinder.FindState", trivial)]
pub struct FindState {
    candidates:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, CandidateInfo>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AnalysisCtx;
    pub struct AnalysisState;
    pub struct ExtendContext;
    pub struct ExtendState;
    pub struct CandidateInfo;
    pub struct FindCtx;
    pub struct FindState;
}
