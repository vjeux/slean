//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Normalize/Hyp.lean` (Copyright (c) 2026
//! Lean FRO, LLC, Apache 2.0): the hypotheses the `bv_normalize` pipeline operates on, their
//! sources and instances (`HypSource`'s `deriving` instances are lean-derive's).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::Expr;

use crate::core::rt::message::{MessageData, of_expr, of_str};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{
    Hyp, HypApi, HypSource, HypSourceView,
};
use lean_types::prelude::*;

/// `instToMessageDataHypSource.stripFlatten s`.
pub fn hyp_source_strip_flatten(s: &HypSource) -> HypSource {
    let mut s = s.clone();
    loop {
        let next = match s.view() {
            HypSourceView::AndFlattened { s: inner } => inner.clone(),
            _ => return s,
        };
        s = next;
    }
}

/// `instToMessageDataHypSource.go s`.
pub fn hyp_source_msg(s: &HypSource) -> MessageData {
    let c = MessageData::compose;
    match s.view() {
        HypSourceView::Lctx { fvar } => {
            c(of_str("assumption "), of_expr(&Expr::fvar(fvar.clone())))
        }
        HypSourceView::EnumDomain { n } => c(
            of_str("enum domain size lemma for "),
            crate::data::vocab::message::message_of_name(n.clone()),
        ),
        HypSourceView::StructureProjection { e } => {
            c(of_str("structure lemma projection: "), of_expr(e))
        }
        HypSourceView::AndFlattened { s } => c(
            of_str("and flattening from "),
            hyp_source_msg(&hyp_source_strip_flatten(s)),
        ),
        HypSourceView::Grind => of_str("grind state"),
        HypSourceView::Cegar => of_str("cegar refinement loop"),
        HypSourceView::Epr => of_str("EPR encoding"),
        HypSourceView::_Phantom(..) => unreachable!(),
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `instToMessageDataHypSource.go s`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource.go")]
pub fn entry_hyp_source_msg(s: HypSource) -> MessageData {
    hyp_source_msg(&s)
}

/// `instToMessageDataHypSource.stripFlatten s`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource.stripFlatten",
    boxed
)]
pub fn entry_hyp_source_strip_flatten(s: &HypSource) -> HypSource {
    hyp_source_strip_flatten(s)
}

// ---------------------------------------------------------------------------------------------
// The instances of `HypSource` and `Hyp`

lean_obj::import! {
    /// `instToMessageDataHypSource.go`, as the instance holds it.
    pap fn hyp_source_go_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instToMessageDataHypSource_go" / 1;
    /// `instBEqHyp._lam_0`.
    pap fn beq_hyp_pap() -> Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqHyp___lam__0___boxed" / 2;
    /// `instHashableHyp._lam_0`.
    pap fn hashable_hyp_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instHashableHyp___lam__0___boxed" / 1;
    /// `instToMessageDataHyp._lam_0`.
    pap fn to_message_data_hyp_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_instToMessageDataHyp___lam__0" / 1;
}

/// `instance : ToMessageData HypSource`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHypSource",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Hyp"
)]
pub fn inst_to_message_data_hyp_source() -> Obj {
    hyp_source_go_pap().into_obj()
}

/// `instBEqHyp._lam_0`: hypotheses are equal when their types are.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp._lam_0", boxed)]
pub fn beq_hyp(lhs: &Obj, rhs: &Obj) -> u8 {
    let (lhs, rhs) = (Hyp::cast_ref(lhs), Hyp::cast_ref(rhs));
    slean_leanobj::expr_eq::expr_eqv(lhs.r#type(), rhs.r#type()) as u8
}

/// `instance : BEq Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Hyp"
)]
pub fn inst_beq_hyp() -> Obj {
    beq_hyp_pap().into_obj()
}

/// `instHashableHyp._lam_0`: the type's hash.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp._lam_0", boxed)]
pub fn hash_hyp(hyp: &Obj) -> u64 {
    let hyp = Hyp::cast_ref(hyp);
    crate::data::vocab::expr::hash(hyp.r#type())
}

/// `instance : Hashable Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Hyp"
)]
pub fn inst_hashable_hyp() -> Obj {
    hashable_hyp_pap().into_obj()
}

/// `instToMessageDataHyp._lam_0`: the type.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHyp._lam_0")]
pub fn to_message_data_hyp(hyp: Obj) -> MessageData {
    of_expr(Hyp::from_obj(hyp).r#type())
}

/// `instance : ToMessageData Hyp`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.instToMessageDataHyp",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Hyp"
)]
pub fn inst_to_message_data_hyp() -> Obj {
    to_message_data_hyp_pap().into_obj()
}
