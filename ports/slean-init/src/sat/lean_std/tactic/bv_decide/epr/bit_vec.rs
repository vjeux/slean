//! Port of Lean v4.37.0's `src/Std/Tactic/BVDecide/EPR/BitVec.lean` (Copyright (c) 2026 Lean
//! FRO, LLC, Apache 2.0): the computable declarations of the EPR to `BitVec` encoding, the left
//! inverse `toSortAux`, MBQI's `instConst`, and the tables of the `toBvPredₙ` encodings
//! (`declare_bv_preds 64`; the encodings themselves and their theorems are noncomputable).

use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::Prod;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;

/// `maxToBvPredArity`: the arities `declare_bv_preds` generates encodings for, `1` to this.
pub const MAX_TO_BV_PRED_ARITY: u64 = 64;

/// `Std.Tactic.BVDecide.EPR.BitVec ++ .mkSimple s`.
fn ns_name(s: &str) -> Name {
    ["Std", "Tactic", "BVDecide", "EPR", "BitVec", s]
        .iter()
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

/// `toBvPredNames kind n`, in the namespace: `toBvPred<kind>ₙ` and its theorem
/// `toBvPred<kind>ₙ_toBvAux_eq`.
pub fn to_bv_pred_names(kind: &str, n: u64) -> (Name, Name) {
    let sub = crate::core_data::init::data::repr::nat_to_subscript_string(Nat::from_u64(n));
    let pred = format!("toBvPred{kind}{}", sub.as_str());
    (ns_name(&pred), ns_name(&format!("{pred}_toBvAux_eq")))
}

/// `Std.HashMap.ofList [(toBvPred<kind>ᵢ, i) | i ∈ 1...=64]`.
fn arity_table(kind: &str) -> HashMap<Name, Nat> {
    (1..=MAX_TO_BV_PRED_ARITY).fold(HashMap::empty(), |m, i| {
        m.insert(to_bv_pred_names(kind, i).0, Nat::from_u64(i))
    })
}

/// `#[(toBvPred<kind>ᵢ, toBvPred<kind>ᵢ_toBvAux_eq) | i ∈ 1...=64]`.
fn decl_table(kind: &str) -> LArray<Prod<Name, Name>> {
    LArray::from_vec(
        (1..=MAX_TO_BV_PRED_ARITY)
            .map(|i| {
                let (pred, thm) = to_bv_pred_names(kind, i);
                Prod::new(pred, thm)
            })
            .collect(),
    )
}

/// `maxToBvPredArity`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.maxToBvPredArity",
    module = "Std.Tactic.BVDecide.EPR.BitVec"
)]
pub fn max_to_bv_pred_arity() -> Nat {
    Nat::from_u64(MAX_TO_BV_PRED_ARITY)
}

/// `toBvPredPropArity`: the arity of each `toBvPredPropₙ`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.toBvPredPropArity",
    module = "Std.Tactic.BVDecide.EPR.BitVec"
)]
pub fn to_bv_pred_prop_arity() -> HashMap<Name, Nat> {
    arity_table("Prop")
}

/// `toBvPredPropDecls`: each `toBvPredPropₙ` with its theorem.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.toBvPredPropDecls",
    module = "Std.Tactic.BVDecide.EPR.BitVec"
)]
pub fn to_bv_pred_prop_decls() -> LArray<Prod<Name, Name>> {
    decl_table("Prop")
}

/// `toBvPredBoolArity`: the arity of each `toBvPredBoolₙ`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.toBvPredBoolArity",
    module = "Std.Tactic.BVDecide.EPR.BitVec"
)]
pub fn to_bv_pred_bool_arity() -> HashMap<Name, Nat> {
    arity_table("Bool")
}

/// `toBvPredBoolDecls`: each `toBvPredBoolₙ` with its theorem.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.toBvPredBoolDecls",
    module = "Std.Tactic.BVDecide.EPR.BitVec"
)]
pub fn to_bv_pred_bool_decls() -> LArray<Prod<Name, Name>> {
    decl_table("Bool")
}

/// `toSortAux elems default x`: the `x.toNat`-th element, `default` past the end.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.toSortAux",
    erased = [0],
    boxed,
    red_arg(x2 borrowed, x3 borrowed, x4),
    red_arg_boxed
)]
pub fn to_sort_aux(
    _n: &Nat,
    elems: &lean_types::List<Obj>,
    default: &Obj,
    x: lean_types::init::prelude::BitVec,
) -> Obj {
    use lean_types::ListApi as _;
    let i = x.to_fin().val().to_u64().map_or(usize::MAX, |i| i as usize);
    elems
        .iter()
        .nth(i)
        .cloned()
        .unwrap_or_else(|| default.clone())
}

/// `instConst _quantIdx default`: `default` (an opaque constant to MBQI).
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.instConst",
    erased = [0],
    boxed,
    red_arg(x2 borrowed),
    red_arg_boxed
)]
pub fn inst_const(_quant_idx: &Nat, default: &Obj) -> Obj {
    default.clone()
}
