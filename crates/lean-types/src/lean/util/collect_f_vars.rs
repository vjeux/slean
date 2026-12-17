//! Lean module `Lean.Util.CollectFVars`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.CollectFVars.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::expr::Expr>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>::nil(); 16]))))), <crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::expr::FVarId, lean_obj::Obj>>::leaf()))), lean_obj::LArray::from_vec(vec![])))]
pub struct State {
    visited_expr: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    fvar_set: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    fvar_ids: lean_obj::LArray<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
