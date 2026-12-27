//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/Seq.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): what a
//! program can call of it by name. The operations themselves are [`slean_base::ac::Seq`]'s.

use lean_types::init::grind::ac::Seq;
use slean_init::tactics::init::grind::ac::block;
use std::cmp::Ordering;

/// `Seq.compare s₁ s₂`, as compiled code passes an `Ordering`: `lt`, `eq`, `gt` = 0, 1, 2.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.compare", boxed, ret_repr = u8)]
pub fn compare(s1: &Seq, s2: &Seq) -> u8 {
    match block(s1).compare(&block(s2)) {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// `a` (private, `AC/Seq.lean`): `1`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.a",
    module = "Lean.Meta.Tactic.Grind.AC.Seq"
)]
pub fn a() -> lean_obj::Nat {
    lean_obj::Nat::small(1)
}

mod seq_paps {
    lean_obj::import! {
        pub pap fn seq_compare() -> lean_obj::closure::Closure = "l_Lean_Grind_AC_Seq_compare___boxed" / 2;
    }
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
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_", module = "Lean.Meta.Tactic.Grind.AC.Seq")] pub c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_28();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_0 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_1 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_10 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_10" = {
        let x_1 = s("AC");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_11 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_11" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_12 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_12" = {
        let x_1 = s("Seq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_13 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_13" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_12();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_11();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_14 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_14" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_13();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_15 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_15" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_14();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_16 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_16" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_15();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_17 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_17" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_18 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_18" = {
        let x_1 = s("term_::_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_19 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_19" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_18();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_2 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_2" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_20 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_20" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_21 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_21" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_20();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_22 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_22" = {
        let x_1 = s("::");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_23 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_23" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_22();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_24 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_24" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_25 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_25" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_24();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_26 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_26" = {
        let x_1 = boxed(65);
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_25();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_27 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_27" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_26();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_23();
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_21();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_28 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_28" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_27();
        let x_2 = boxed(66);
        let x_3 = boxed(65);
        let x_4 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_19();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_3 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_3" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_4 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_4" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_5 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_5" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_3();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_6 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_6" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_7 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_7" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_6();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_5();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_8 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_8" = {
        let x_1 = s("Grind");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_9 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_9" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
}
