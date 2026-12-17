//! Lean module `Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel",
    trivial
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.Tactic.BVDecide.Cegar.instInhabitedFunModel"))]
#[lean(default = <FunModel as FunModelApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::meta::sym::expr_ptr::ExprPtr, Entry> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::meta::sym::expr_ptr::ExprPtr, Entry>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Obj>>::nil(); 16]))))))]
pub struct FunModel {
    model: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        Entry,
    >,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel.Entry",
    trivial
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.Tactic.BVDecide.Cegar.FunModel.instInhabitedEntry"))]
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

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FunModel;
    pub struct Entry;
}
