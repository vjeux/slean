//! Std/Data/TreeSet/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29). A `TreeSet α cmp` is its
//! `TreeMap α Unit cmp`, so its `Impl` tree.

use lean_obj::{Obj, Value};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::{List, ListApi};
use slean_rt::containers::tree_map::raw;

/// `Std.TreeSet.isEmpty t` (`Impl.isEmpty`: `true` for `leaf`).
#[lean_obj::lean_export("Std.TreeSet.isEmpty", erased = [0], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn tree_set_is_empty(_cmp: &Obj, t: &TreeSet<Obj>) -> bool {
    raw::size(t.as_obj()) == 0
}

/// `Std.TreeSet.toList t` (`Impl.keys`, a `foldr` consing each key): the elements in order.
#[lean_obj::lean_export("Std.TreeSet.toList", erased = [0], boxed, red_arg(x2))]
pub fn tree_set_to_list(_cmp: &Obj, t: TreeSet<Obj>) -> List<Obj> {
    let v = raw::foldl(t.as_obj(), Vec::new(), |mut acc, k, _| {
        acc.push(k.clone());
        acc
    });
    List::from_vec(v)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeSet._auto_1", module = "Std.Data.TreeSet.Basic")] pub c_l_std_treeset_auto_1 "Std.TreeSet._auto_1" = { c_l_std_treeset_auto_1_closed_25() } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_auto_1_closed_0 "Std.TreeSet._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_auto_1_closed_1 "Std.TreeSet._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_auto_1_closed_10 "Std.TreeSet._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_auto_1_closed_14 "Std.TreeSet._auto_1._closed_14" = { s("compare") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_auto_1_closed_2 "Std.TreeSet._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_auto_1_closed_25 "Std.TreeSet._auto_1._closed_25" = {
        let v7979_x_1 = boxed(0);
        let v7978_x_1 = c_l_std_treeset_auto_1_closed_14();
        let v7979_x_2 = f_l_lean_name_mkstr1(v7978_x_1.clone());
        let v7977_x_1 = nat(7);
        let v7977_x_2 = nat(0);
        let v7977_x_3 = c_l_std_treeset_auto_1_closed_14();
        let v7979_x_3 = ctor(0, [v7977_x_3.clone(), v7977_x_2.clone(), v7977_x_1.clone()], 0).finish();
        let v7979_x_4 = boxed(2);
        let v7980_x_1 = ctor(3, [v7979_x_4.clone(), v7979_x_3.clone(), v7979_x_2.clone(), v7979_x_1.clone()], 0).finish();
        let v7975_x_1 = c_l_std_treeset_auto_1_closed_10();
        let v7976_x_1 = f_l_lean_mkatom(v7975_x_1.clone());
        let v7976_x_2 = c_l_std_treeset_auto_1_closed_5();
        let v7980_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7976_x_2.clone()).push(v7976_x_1.clone()));
        let v7981_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7980_x_2.clone()).push(v7980_x_1.clone()));
        let v7974_x_1 = c_l_std_treeset_auto_1_closed_10();
        let v7974_x_2 = c_l_std_treeset_auto_1_closed_2();
        let v7974_x_3 = c_l_std_treeset_auto_1_closed_1();
        let v7974_x_4 = c_l_std_treeset_auto_1_closed_0();
        let v7981_x_2 = f_l_lean_name_mkstr4(v7974_x_4.clone(), v7974_x_3.clone(), v7974_x_2.clone(), v7974_x_1.clone());
        let v7981_x_3 = boxed(2);
        let v7982_x_1 = ctor(1, [v7981_x_3.clone(), v7981_x_2.clone(), v7981_x_1.clone()], 0).finish();
        let v7982_x_2 = c_l_std_treeset_auto_1_closed_5();
        let v7983_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7982_x_2.clone()).push(v7982_x_1.clone()));
        let v7992_x_1 = s("null");
        let v7983_x_2 = f_l_lean_name_mkstr1(v7992_x_1.clone());
        let v7983_x_3 = boxed(2);
        let v7984_x_1 = ctor(1, [v7983_x_3.clone(), v7983_x_2.clone(), v7983_x_1.clone()], 0).finish();
        let v7984_x_2 = c_l_std_treeset_auto_1_closed_5();
        let v7985_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7984_x_2.clone()).push(v7984_x_1.clone()));
        let v7990_x_1 = s("tacticSeq1Indented");
        let v7990_x_2 = c_l_std_treeset_auto_1_closed_2();
        let v7990_x_3 = c_l_std_treeset_auto_1_closed_1();
        let v7990_x_4 = c_l_std_treeset_auto_1_closed_0();
        let v7985_x_2 = f_l_lean_name_mkstr4(v7990_x_4.clone(), v7990_x_3.clone(), v7990_x_2.clone(), v7990_x_1.clone());
        let v7985_x_3 = boxed(2);
        let v7986_x_1 = ctor(1, [v7985_x_3.clone(), v7985_x_2.clone(), v7985_x_1.clone()], 0).finish();
        let v7986_x_2 = c_l_std_treeset_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7986_x_2.clone()).push(v7986_x_1.clone()));
        let v7988_x_1 = s("tacticSeq");
        let v7988_x_2 = c_l_std_treeset_auto_1_closed_2();
        let v7988_x_3 = c_l_std_treeset_auto_1_closed_1();
        let v7988_x_4 = c_l_std_treeset_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v7988_x_4.clone(), v7988_x_3.clone(), v7988_x_2.clone(), v7988_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_auto_1_closed_5 "Std.TreeSet._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeSet.ofArray._auto_1", module = "Std.Data.TreeSet.Basic")] pub c_l_std_treeset_ofarray_auto_1 "Std.TreeSet.ofArray._auto_1" = { c_l_std_treeset_auto_1_closed_25() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeSet.ofList._auto_1", module = "Std.Data.TreeSet.Basic")] pub c_l_std_treeset_oflist_auto_1 "Std.TreeSet.ofList._auto_1" = { c_l_std_treeset_auto_1_closed_25() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeSet.term_~m_", module = "Std.Data.TreeSet.Basic")] pub c_l_std_treeset_term_x7em "Std.TreeSet.term_~m_" = {
        let x_1 = c_l_std_treeset_term_x7em_00_closed_12();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_0 "Std.TreeSet.term_~m_._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_1 "Std.TreeSet.term_~m_._closed_1" = {
        let x_1 = s("TreeSet");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_10 "Std.TreeSet.term_~m_._closed_10" = {
        let x_1 = boxed(51);
        let x_2 = c_l_std_treeset_term_x7em_00_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_11 "Std.TreeSet.term_~m_._closed_11" = {
        let x_1 = c_l_std_treeset_term_x7em_00_closed_10();
        let x_2 = c_l_std_treeset_term_x7em_00_closed_7();
        let x_3 = c_l_std_treeset_term_x7em_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_12 "Std.TreeSet.term_~m_._closed_12" = {
        let x_1 = c_l_std_treeset_term_x7em_00_closed_11();
        let x_2 = boxed(51);
        let x_3 = boxed(50);
        let x_4 = c_l_std_treeset_term_x7em_00_closed_3();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_2 "Std.TreeSet.term_~m_._closed_2" = {
        let x_1 = s("term_~m_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_3 "Std.TreeSet.term_~m_._closed_3" = {
        let x_1 = c_l_std_treeset_term_x7em_00_closed_2();
        let x_2 = c_l_std_treeset_term_x7em_00_closed_1();
        let x_3 = c_l_std_treeset_term_x7em_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_4 "Std.TreeSet.term_~m_._closed_4" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_5 "Std.TreeSet.term_~m_._closed_5" = {
        let x_1 = c_l_std_treeset_term_x7em_00_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_6 "Std.TreeSet.term_~m_._closed_6" = {
        let x_1 = s(" ~m ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_7 "Std.TreeSet.term_~m_._closed_7" = {
        let x_1 = c_l_std_treeset_term_x7em_00_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_8 "Std.TreeSet.term_~m_._closed_8" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treeset_term_x7em_00_closed_9 "Std.TreeSet.term_~m_._closed_9" = {
        let x_1 = c_l_std_treeset_term_x7em_00_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
