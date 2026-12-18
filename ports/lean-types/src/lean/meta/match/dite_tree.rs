//! Lean module `Lean.Meta.Match.DiteTree`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Meta.Match.DiteTree.0.Lean.Meta.Match.DiteTree.Node")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Node as NodeApi>::mk(lean_obj::LArray::from_vec(vec![]), <crate::lean_std::data::hash_map::basic::HashMap<crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>, lean_obj::Nat> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>, lean_obj::Nat>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>, lean_obj::Obj>>::nil(); 16]))))))]
pub struct Node {
    hyps: lean_obj::LArray<crate::lean::expr::FVarId>,
    children: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::lean::expr::FVarId, crate::lean::expr::Expr>,
        lean_obj::Nat,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Node;
}
