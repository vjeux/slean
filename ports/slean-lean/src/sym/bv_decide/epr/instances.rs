//! The instances of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/EPR/` modules (Copyright (c)
//! 2026 Lean FRO, LLC, Apache 2.0) whose functions lean-types leaves out (`skip`): each structure's
//! derived `Inhabited` (its `default` and the instance), and `PredEncoding`'s derived `Inhabited`,
//! `Hashable` and `DecidableEq`. `SortId`'s derived instances are lean-derive's (the crate root's
//! `derived` line).

use lean_obj::closure::Closure;
use lean_types::lean::meta::tactic::bv_decide::epr::basic::PredEncoding;

lean_obj::import! {
    /// `instHashablePredEncoding.hash`, as the instance holds it.
    pap fn hash_pred_encoding_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding_hash___boxed" / 1;
}

/// `instInhabitedPredEncoding.default`: `.prop`, the first constructor.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedPredEncoding.default",
    module = "Lean.Meta.Tactic.BVDecide.EPR.Basic"
)]
pub fn inst_inhabited_pred_encoding_default() -> u8 {
    0u8
}

/// `instInhabitedPredEncoding`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedPredEncoding",
    module = "Lean.Meta.Tactic.BVDecide.EPR.Basic"
)]
pub fn inst_inhabited_pred_encoding() -> u8 {
    inst_inhabited_pred_encoding_default()
}

/// `instHashablePredEncoding.hash e`: the derived hash of a constructor without fields.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.EPR.instHashablePredEncoding.hash",
    boxed,
    repr(x0 = u8)
)]
pub fn hash_pred_encoding(e: PredEncoding) -> u64 {
    lean_types::derive::Hashable::hash(&e)
}

/// `instDecidableEqPredEncoding a b`: the same constructor.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.EPR.instDecidableEqPredEncoding",
    boxed,
    repr(x0 = u8, x1 = u8)
)]
pub fn dec_eq_pred_encoding(a: PredEncoding, b: PredEncoding) -> bool {
    matches!(
        (a, b),
        (PredEncoding::Prop, PredEncoding::Prop) | (PredEncoding::Bool, PredEncoding::Bool)
    )
}

/// The instances that are constants, built on first use and kept persistent.
pub mod lean_consts {
    use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
        BvPredInfo, BvSortInfo, EprBvProblem, EprProblem, PredInfo, QuantifiedFact, SortInfo,
    };
    use lean_types::lean::meta::tactic::bv_decide::epr::bit_vec::VarInfo;
    use lean_types::lean::meta::tactic::bv_decide::epr::inst_sets::{InstClass, InstSets};
    use lean_types::lean::meta::tactic::bv_decide::epr::pass::SortCandidate;

    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instHashablePredEncoding", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_insthashablepredencoding "Lean.Meta.Tactic.BVDecide.EPR.instHashablePredEncoding" = {
        lean_obj::Value::into_obj(super::hash_pred_encoding_pap())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSortInfo.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedsortinfo_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSortInfo.default" = {
        lean_obj::Value::into_obj(<SortInfo as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSortInfo", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedsortinfo "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSortInfo" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedsortinfo_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvSortInfo.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedbvsortinfo_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvSortInfo.default" = {
        lean_obj::Value::into_obj(<BvSortInfo as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvSortInfo", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedbvsortinfo "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvSortInfo" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedbvsortinfo_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedPredInfo.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedpredinfo_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedPredInfo.default" = {
        lean_obj::Value::into_obj(<PredInfo as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedPredInfo", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedpredinfo "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedPredInfo" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedpredinfo_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvPredInfo.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedbvpredinfo_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvPredInfo.default" = {
        lean_obj::Value::into_obj(<BvPredInfo as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvPredInfo", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedbvpredinfo "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvPredInfo" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedbvpredinfo_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedQuantifiedFact.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedquantifiedfact_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedQuantifiedFact.default" = {
        lean_obj::Value::into_obj(<QuantifiedFact as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedQuantifiedFact", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedquantifiedfact "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedQuantifiedFact" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedquantifiedfact_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEprProblem.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedeprproblem_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEprProblem.default" = {
        lean_obj::Value::into_obj(<EprProblem as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEprProblem", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedeprproblem "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEprProblem" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedeprproblem_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEprBvProblem.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedeprbvproblem_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEprBvProblem.default" = {
        lean_obj::Value::into_obj(<EprBvProblem as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEprBvProblem", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedeprbvproblem "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEprBvProblem" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedeprbvproblem_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedInstClass.default", module = "Lean.Meta.Tactic.BVDecide.EPR.InstSets")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedinstclass_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedInstClass.default" = {
        lean_obj::Value::into_obj(<InstClass as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedInstClass", module = "Lean.Meta.Tactic.BVDecide.EPR.InstSets")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedinstclass "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedInstClass" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedinstclass_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedInstSets.default", module = "Lean.Meta.Tactic.BVDecide.EPR.InstSets")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedinstsets_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedInstSets.default" = {
        lean_obj::Value::into_obj(<InstSets as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedInstSets", module = "Lean.Meta.Tactic.BVDecide.EPR.InstSets")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedinstsets "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedInstSets" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedinstsets_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSortCandidate.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Pass")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedsortcandidate_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSortCandidate.default" = {
        lean_obj::Value::into_obj(<SortCandidate as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.EPR.Pass.0.Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSortCandidate", module = "Lean.Meta.Tactic.BVDecide.EPR.Pass")] pub c_l_private_lean_meta_tactic_bvdecide_epr_pass_instinhabitedsortcandidate "_private.Lean.Meta.Tactic.BVDecide.EPR.Pass.0.Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSortCandidate" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedsortcandidate_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedVarInfo.default", module = "Lean.Meta.Tactic.BVDecide.EPR.BitVec")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedvarinfo_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedVarInfo.default" = {
        lean_obj::Value::into_obj(<VarInfo as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.EPR.BitVec.0.Lean.Meta.Tactic.BVDecide.EPR.instInhabitedVarInfo", module = "Lean.Meta.Tactic.BVDecide.EPR.BitVec")] pub c_l_private_lean_meta_tactic_bvdecide_epr_bitvec_instinhabitedvarinfo "_private.Lean.Meta.Tactic.BVDecide.EPR.BitVec.0.Lean.Meta.Tactic.BVDecide.EPR.instInhabitedVarInfo" = { c_l_lean_meta_tactic_bvdecide_epr_instinhabitedvarinfo_default() } }
}
