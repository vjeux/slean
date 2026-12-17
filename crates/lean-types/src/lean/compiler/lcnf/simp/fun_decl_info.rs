//! Lean module `Lean.Compiler.LCNF.Simp.FunDeclInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Compiler.LCNF.Simp.FunDeclInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::compiler::lcnf::simp::fun_decl_info::FunDeclInfo::Once)]
pub enum FunDeclInfo {
    Once,
    Many,
    MustInline,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.FunDeclInfoMap", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <FunDeclInfoMap as FunDeclInfoMapApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, crate::Boxed<FunDeclInfo>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, crate::Boxed<FunDeclInfo>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16]))))))]
pub struct FunDeclInfoMap {
    map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        crate::Boxed<FunDeclInfo>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FunDeclInfoMap;
}
