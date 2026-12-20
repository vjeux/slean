//! Lean module `Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.RoundSortInfo"
)]
#[derive(LeanInhabited)]
#[lean(default =<RoundSortInfo as RoundSortInfoApi>:: mk (< lean_obj::LArray<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec>>:: new () ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, crate::lean::expr::Expr> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, crate::lean::expr::Expr>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec, lean_obj::Obj>>:: nil () ; 16]))))))]
pub struct RoundSortInfo {
    values: lean_obj::LArray<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
    >,
    inv: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
        crate::lean::expr::Expr,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RoundSortInfo;
}
