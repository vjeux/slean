//! Lean module `Lean.Compiler.LCNF.ExplicitRC`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.DerivedValInfo"
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Compiler.LCNF.instInhabitedDerivedValInfo"))]
#[lean(default = <crate::lean::compiler::lcnf::explicit_rc::DerivedValInfo as crate::lean::compiler::lcnf::explicit_rc::DerivedValInfoApi>::mk(<lean_obj::LArray<crate::lean::expr::FVarId>>::new(), <crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))))))]
pub struct DerivedValInfo {
    parents: lean_obj::LArray<crate::lean::expr::FVarId>,
    children: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.LiveVars")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Compiler.LCNF.instInhabitedLiveVars"))]
#[lean(default = <LiveVars as LiveVarsApi>::mk(<crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16]))))), <crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))))))]
pub struct LiveVars {
    vars: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
    borrows: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.VarInfo")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Compiler.LCNF.instInhabitedVarInfo"))]
#[lean(default = <VarInfo as VarInfoApi>::mk(false, false, false, lean_obj::Nat::from_u64(0), <crate::Option<crate::lean::compiler::lcnf::basic::CtorInfo> as crate::OptionApi<_>>::none()))]
pub struct VarInfo {
    is_possible_ref: bool,
    is_definite_ref: bool,
    persistent: bool,
    idx: lean_obj::Nat,
    ctor_info: crate::Option<crate::lean::compiler::lcnf::basic::CtorInfo>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DerivedValInfo;
    pub struct LiveVars;
    pub struct VarInfo;
}
