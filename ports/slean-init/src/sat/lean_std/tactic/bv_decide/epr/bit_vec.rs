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
/// `toBvPred<kind>ₙ_eq_of_toSortAux_eq` (Lean v4.38.0-rc2).
pub fn to_bv_pred_names(kind: &str, n: u64) -> (Name, Name) {
    let sub = crate::core_data::init::data::repr::nat_to_subscript_string(Nat::from_u64(n));
    let pred = format!("toBvPred{kind}{}", sub.as_str());
    (
        ns_name(&pred),
        ns_name(&format!("{pred}_eq_of_toSortAux_eq")),
    )
}

/// `Std.HashMap.ofList [(toBvPred<kind>ᵢ, i) | i ∈ 1...=64]`.
fn arity_table(kind: &str) -> HashMap<Name, Nat> {
    (1..=MAX_TO_BV_PRED_ARITY).fold(HashMap::empty(), |m, i| {
        m.insert(to_bv_pred_names(kind, i).0, Nat::from_u64(i))
    })
}

/// `#[(toBvPred<kind>ᵢ, toBvPred<kind>ᵢ_eq_of_toSortAux_eq) | i ∈ 1...=64]`.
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

/// `maxToBvFunArity`: the arities `declare_bv_funs` generates encodings for, `1` to this.
pub const MAX_TO_BV_FUN_ARITY: u64 = 32;

/// `toBvFunNames n`: `toBvFunₙ`, `toSortAux_toBvFunₙ_eq`, `inImage_toBvFunₙ`.
pub fn to_bv_fun_names(n: u64) -> (Name, Name, Name) {
    let sub = crate::core_data::init::data::repr::nat_to_subscript_string(Nat::from_u64(n));
    let f = format!("toBvFun{}", sub.as_str());
    (
        ns_name(&f),
        ns_name(&format!("toSortAux_{f}_eq")),
        ns_name(&format!("inImage_{f}")),
    )
}

/// `maxToBvFunArity`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.maxToBvFunArity",
    module = "Std.Tactic.BVDecide.EPR.BitVec"
)]
pub fn max_to_bv_fun_arity() -> Nat {
    Nat::from_u64(MAX_TO_BV_FUN_ARITY)
}

/// `toBvFunArity`: the arity of each `toBvFunₙ`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.toBvFunArity",
    module = "Std.Tactic.BVDecide.EPR.BitVec"
)]
pub fn to_bv_fun_arity() -> HashMap<Name, Nat> {
    (1..=MAX_TO_BV_FUN_ARITY).fold(HashMap::empty(), |m, i| {
        m.insert(to_bv_fun_names(i).0, Nat::from_u64(i))
    })
}

/// `toBvFunDecls`: each `(toBvFunₙ, toSortAux_toBvFunₙ_eq, inImage_toBvFunₙ)`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.toBvFunDecls",
    module = "Std.Tactic.BVDecide.EPR.BitVec"
)]
pub fn to_bv_fun_decls() -> LArray<Prod<Name, Prod<Name, Name>>> {
    LArray::from_vec(
        (1..=MAX_TO_BV_FUN_ARITY)
            .map(|i| {
                let (f, dec, img) = to_bv_fun_names(i);
                Prod::new(f, Prod::new(dec, img))
            })
            .collect(),
    )
}

/// `instConst w _sortIdx _varIdx : BitVec w := 0#w` (an opaque constant to MBQI).
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.EPR.BitVec.instConst",
    boxed,
    red_arg(x0 borrowed),
    red_arg_boxed
)]
pub fn inst_const(_w: &Nat, _sort_idx: &Nat, _var_idx: &Nat) -> lean_types::init::prelude::BitVec {
    use lean_obj::Value as _;
    lean_types::init::prelude::BitVec::from_obj(Nat::small(0).into_obj())
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_", module = "Std.Tactic.BVDecide.EPR.BitVec")] pub c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_28();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_0 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_1 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_1" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_10 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_10" = {
        let x_1 = s("BitVec");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_11 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_11" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_10();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_12 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_12" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_11();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_13 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_13" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_2();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_12();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_14 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_14" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_4();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_13();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_15 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_15" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_6();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_14();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_16 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_16" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_8();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_15();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_17 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_17" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_10();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_18 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_18" = {
        let x_1 = s("commandDeclare_bv_pred_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_19 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_19" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_18();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_2 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_2" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_20 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_20" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_21 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_21" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_20();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_22 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_22" = {
        let x_1 = s("declare_bv_pred");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_23 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_23" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_22();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_24 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_24" = {
        let x_1 = s("num");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_25 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_25" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_24();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_26 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_26" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_25();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_27 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_27" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_26();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_23();
        let x_3 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_21();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_28 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_28" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_27();
        let x_2 = boxed(1022);
        let x_3 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_19();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_3 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_3" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_2();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_4 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_4" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_5 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_5" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_4();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_3();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_6 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_6" = {
        let x_1 = s("BVDecide");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_7 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_7" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_6();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_5();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_8 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_8" = {
        let x_1 = s("EPR");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_9 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_pred_._closed_9" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_8();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_preds_", module = "Std.Tactic.BVDecide.EPR.BitVec")] pub c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_preds_" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_0 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_preds_._closed_0" = {
        let x_1 = s("commandDeclare_bv_preds_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_1 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_preds_._closed_1" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_0();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_2 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_preds_._closed_2" = {
        let x_1 = s("declare_bv_preds");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_3 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_preds_._closed_3" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_4 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_preds_._closed_4" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_26();
        let x_2 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_3();
        let x_3 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_pred_00_closed_21();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_5 "_private.Std.Tactic.BVDecide.EPR.BitVec.0.Std.Tactic.BVDecide.EPR.BitVec.commandDeclare_bv_preds_._closed_5" = {
        let x_1 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_4();
        let x_2 = boxed(1022);
        let x_3 = c_l_private_std_tactic_bvdecide_epr_bitvec_0_std_tactic_bvdecide_epr_bitvec_commanddeclare_bv_preds_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
