//! Lean module `Lean.Meta.Tactic.BVDecide.EPR.InstSets`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.InstClass")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <InstClass as InstClassApi>::mk(<crate::lean::meta::tactic::bv_decide::epr::basic::SortId as crate::derive::Inhabited>::default_value(), false, lean_obj::LArray::from_vec(vec![]), <crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::expr::Expr>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>::nil(); 16]))))), <crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::expr::Expr>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>::nil(); 16]))))), <crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat> as crate::lean_std::data::hash_set::basic::HashSetApi<lean_obj::Nat>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>::nil(); 16])))))))]
pub struct InstClass {
    sort: crate::lean::meta::tactic::bv_decide::epr::basic::SortId,
    full: bool,
    terms: lean_obj::LArray<crate::lean::expr::Expr>,
    term_set: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    exceptions: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    avoid: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.InstSets")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <InstSets as InstSetsApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, InstClass> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, InstClass>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>::nil(); 16])))), lean_obj::LArray::from_vec(vec![]), <crate::lean_std::data::hash_map::basic::HashMap<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>, lean_obj::Nat> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>, lean_obj::Nat>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>, lean_obj::Obj>>::nil(); 16]))))))]
pub struct InstSets {
    classes: crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, InstClass>,
    var_roots: lean_obj::LArray<lean_obj::LArray<lean_obj::Nat>>,
    pos_root: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>,
        lean_obj::Nat,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InstClass;
    pub struct InstSets;
}
