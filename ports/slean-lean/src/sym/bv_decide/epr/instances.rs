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
    use lean_obj::cst::{boxed, ctor, obj};
    use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
        BvPredInfo, BvQuantifiedFact, BvSortInfo, BvUniverse, EncodedTerm, EprBvProblem,
        EprProblem, IntroducedElement, IntroducedElements, IntroductionTemplate, PredInfo,
        QuantifiedFact, Segment, SegmentDescr, SortInfo,
    };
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
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEncodedTerm.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_encoded_term_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEncodedTerm.default" = { lean_obj::Value::into_obj(<EncodedTerm as lean_types::derive::Inhabited>::default_value()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEncodedTerm", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_encoded_term "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedEncodedTerm" = { c_l_instinhabited_encoded_term_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvUniverse.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_bv_universe_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvUniverse.default" = { lean_obj::Value::into_obj(<BvUniverse as lean_types::derive::Inhabited>::default_value()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvUniverse", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_bv_universe "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvUniverse" = { c_l_instinhabited_bv_universe_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSegmentDescr.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_segment_descr_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSegmentDescr.default" = {
        use lean_types::lean::expr::ExprApi as _;
        let e = lean_obj::Value::into_obj(lean_types::lean::expr::Expr::bvar(lean_obj::Nat::small(0)));
        let f = lean_obj::Value::into_obj(lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(0)));
        lean_obj::Obj::new_ctor(0, [e.clone(), lean_obj::Obj::boxed(0), e, lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new()), f.clone(), f.clone(), f], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSegmentDescr", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_segment_descr "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSegmentDescr" = { c_l_instinhabited_segment_descr_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSegment.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_segment_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSegment.default" = {
        use lean_types::lean::expr::ExprApi as _;
        let e = lean_obj::Value::into_obj(lean_types::lean::expr::Expr::bvar(lean_obj::Nat::small(0)));
        let f = lean_obj::Value::into_obj(lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(0)));
        lean_obj::Obj::new_ctor(0, [c_l_instinhabited_segment_descr_default(), e, f.clone(), f], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSegment", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_segment "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedSegment" = { c_l_instinhabited_segment_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroducedElement.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_introduced_element_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroducedElement.default" = { lean_obj::Value::into_obj(<IntroducedElement as lean_types::derive::Inhabited>::default_value()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroducedElement", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_introduced_element "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroducedElement" = { c_l_instinhabited_introduced_element_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroducedElements.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_introduced_elements_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroducedElements.default" = { lean_obj::Value::into_obj(<IntroducedElements as lean_types::derive::Inhabited>::default_value()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroducedElements", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_introduced_elements "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroducedElements" = { c_l_instinhabited_introduced_elements_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroductionTemplate.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_introduction_template_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroductionTemplate.default" = { lean_obj::Value::into_obj(<IntroductionTemplate as lean_types::derive::Inhabited>::default_value()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroductionTemplate", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_introduction_template "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedIntroductionTemplate" = { c_l_instinhabited_introduction_template_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvQuantifiedFact.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_bv_quantified_fact_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvQuantifiedFact.default" = { lean_obj::Value::into_obj(<BvQuantifiedFact as lean_types::derive::Inhabited>::default_value()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvQuantifiedFact", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_instinhabited_bv_quantified_fact "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedBvQuantifiedFact" = { c_l_instinhabited_bv_quantified_fact_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedFunInfo", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedfuninfo "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedFunInfo" = {
        let x_1 = c_l_lean_meta_tactic_bvdecide_epr_instinhabitedfuninfo_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.instInhabitedFunInfo.default", module = "Lean.Meta.Tactic.BVDecide.EPR.Basic")] pub c_l_lean_meta_tactic_bvdecide_epr_instinhabitedfuninfo_default "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedFunInfo.default" = {
        let x_1 = c_l_lean_meta_tactic_bvdecide_epr_instinhabitedfuninfo_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_tactic_bvdecide_epr_instinhabitedfuninfo_default_closed_0 "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedFunInfo.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_meta_tactic_bvdecide_epr_instinhabitedpredinfo_default_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_tactic_bvdecide_epr_instinhabitedpredinfo_default_closed_0 "Lean.Meta.Tactic.BVDecide.EPR.instInhabitedPredInfo.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
}
