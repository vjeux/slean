//! Std/Data/TreeMap/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29). A `TreeMap` is its `Impl`
//! tree (one-field wrappers), whose order (`cmp`) is a parameter, not data.

use lean_obj::{Obj, Value};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::{List, ListApi, Prod, ProdApi};
use slean_rt::containers::tree_map::raw;

/// `Std.TreeMap.isEmpty t` (`Impl.isEmpty`: `true` for `leaf`).
#[lean_obj::lean_export("Std.TreeMap.isEmpty", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn tree_map_is_empty(_cmp: &Obj, t: &TreeMap<Obj, Obj>) -> bool {
    raw::size(t.as_obj()) == 0
}

/// `Std.TreeMap.toList t` (`Impl.Const.toList`, a `foldr` consing `(k, v)`): the bindings in key
/// order.
#[lean_obj::lean_export("Std.TreeMap.toList", erased = [0, 1], boxed, red_arg(x3))]
pub fn tree_map_to_list(_cmp: &Obj, t: TreeMap<Obj, Obj>) -> List<Prod<Obj, Obj>> {
    let v = raw::foldl(t.as_obj(), Vec::new(), |mut acc, k, v| {
        acc.push(Prod::new(k.clone(), v.clone()));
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
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeMap._auto_1", module = "Std.Data.TreeMap.Basic")] pub c_l_std_treemap_auto_1 "Std.TreeMap._auto_1" = { c_l_std_treemap_auto_1_closed_25() } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_auto_1_closed_0 "Std.TreeMap._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_auto_1_closed_1 "Std.TreeMap._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_auto_1_closed_10 "Std.TreeMap._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_auto_1_closed_14 "Std.TreeMap._auto_1._closed_14" = { s("compare") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_auto_1_closed_2 "Std.TreeMap._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_auto_1_closed_25 "Std.TreeMap._auto_1._closed_25" = {
        let v7960_x_1 = boxed(0);
        let v7959_x_1 = c_l_std_treemap_auto_1_closed_14();
        let v7960_x_2 = f_l_lean_name_mkstr1(v7959_x_1.clone());
        let v7958_x_1 = nat(7);
        let v7958_x_2 = nat(0);
        let v7958_x_3 = c_l_std_treemap_auto_1_closed_14();
        let v7960_x_3 = ctor(0, [v7958_x_3.clone(), v7958_x_2.clone(), v7958_x_1.clone()], 0).finish();
        let v7960_x_4 = boxed(2);
        let v7961_x_1 = ctor(3, [v7960_x_4.clone(), v7960_x_3.clone(), v7960_x_2.clone(), v7960_x_1.clone()], 0).finish();
        let v7956_x_1 = c_l_std_treemap_auto_1_closed_10();
        let v7957_x_1 = f_l_lean_mkatom(v7956_x_1.clone());
        let v7957_x_2 = c_l_std_treemap_auto_1_closed_5();
        let v7961_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7957_x_2.clone()).push(v7957_x_1.clone()));
        let v7962_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7961_x_2.clone()).push(v7961_x_1.clone()));
        let v7955_x_1 = c_l_std_treemap_auto_1_closed_10();
        let v7955_x_2 = c_l_std_treemap_auto_1_closed_2();
        let v7955_x_3 = c_l_std_treemap_auto_1_closed_1();
        let v7955_x_4 = c_l_std_treemap_auto_1_closed_0();
        let v7962_x_2 = f_l_lean_name_mkstr4(v7955_x_4.clone(), v7955_x_3.clone(), v7955_x_2.clone(), v7955_x_1.clone());
        let v7962_x_3 = boxed(2);
        let v7963_x_1 = ctor(1, [v7962_x_3.clone(), v7962_x_2.clone(), v7962_x_1.clone()], 0).finish();
        let v7963_x_2 = c_l_std_treemap_auto_1_closed_5();
        let v7964_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7963_x_2.clone()).push(v7963_x_1.clone()));
        let v7973_x_1 = s("null");
        let v7964_x_2 = f_l_lean_name_mkstr1(v7973_x_1.clone());
        let v7964_x_3 = boxed(2);
        let v7965_x_1 = ctor(1, [v7964_x_3.clone(), v7964_x_2.clone(), v7964_x_1.clone()], 0).finish();
        let v7965_x_2 = c_l_std_treemap_auto_1_closed_5();
        let v7966_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7965_x_2.clone()).push(v7965_x_1.clone()));
        let v7971_x_1 = s("tacticSeq1Indented");
        let v7971_x_2 = c_l_std_treemap_auto_1_closed_2();
        let v7971_x_3 = c_l_std_treemap_auto_1_closed_1();
        let v7971_x_4 = c_l_std_treemap_auto_1_closed_0();
        let v7966_x_2 = f_l_lean_name_mkstr4(v7971_x_4.clone(), v7971_x_3.clone(), v7971_x_2.clone(), v7971_x_1.clone());
        let v7966_x_3 = boxed(2);
        let v7967_x_1 = ctor(1, [v7966_x_3.clone(), v7966_x_2.clone(), v7966_x_1.clone()], 0).finish();
        let v7967_x_2 = c_l_std_treemap_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v7967_x_2.clone()).push(v7967_x_1.clone()));
        let v7969_x_1 = s("tacticSeq");
        let v7969_x_2 = c_l_std_treemap_auto_1_closed_2();
        let v7969_x_3 = c_l_std_treemap_auto_1_closed_1();
        let v7969_x_4 = c_l_std_treemap_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v7969_x_4.clone(), v7969_x_3.clone(), v7969_x_2.clone(), v7969_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_auto_1_closed_5 "Std.TreeMap._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeMap.ofArray._auto_1", module = "Std.Data.TreeMap.Basic")] pub c_l_std_treemap_ofarray_auto_1 "Std.TreeMap.ofArray._auto_1" = { c_l_std_treemap_auto_1_closed_25() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeMap.ofList._auto_1", module = "Std.Data.TreeMap.Basic")] pub c_l_std_treemap_oflist_auto_1 "Std.TreeMap.ofList._auto_1" = { c_l_std_treemap_auto_1_closed_25() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeMap.unitOfArray._auto_1", module = "Std.Data.TreeMap.Basic")] pub c_l_std_treemap_unitofarray_auto_1 "Std.TreeMap.unitOfArray._auto_1" = { c_l_std_treemap_auto_1_closed_25() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeMap.unitOfList._auto_1", module = "Std.Data.TreeMap.Basic")] pub c_l_std_treemap_unitoflist_auto_1 "Std.TreeMap.unitOfList._auto_1" = { c_l_std_treemap_auto_1_closed_25() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.TreeMap.term_~m_", module = "Std.Data.TreeMap.Basic")] pub c_l_std_treemap_term_x7em "Std.TreeMap.term_~m_" = {
        let x_1 = c_l_std_treemap_term_x7em_00_closed_12();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_0 "Std.TreeMap.term_~m_._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_1 "Std.TreeMap.term_~m_._closed_1" = {
        let x_1 = s("TreeMap");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_10 "Std.TreeMap.term_~m_._closed_10" = {
        let x_1 = boxed(51);
        let x_2 = c_l_std_treemap_term_x7em_00_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_11 "Std.TreeMap.term_~m_._closed_11" = {
        let x_1 = c_l_std_treemap_term_x7em_00_closed_10();
        let x_2 = c_l_std_treemap_term_x7em_00_closed_7();
        let x_3 = c_l_std_treemap_term_x7em_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_12 "Std.TreeMap.term_~m_._closed_12" = {
        let x_1 = c_l_std_treemap_term_x7em_00_closed_11();
        let x_2 = boxed(51);
        let x_3 = boxed(50);
        let x_4 = c_l_std_treemap_term_x7em_00_closed_3();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_2 "Std.TreeMap.term_~m_._closed_2" = {
        let x_1 = s("term_~m_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_3 "Std.TreeMap.term_~m_._closed_3" = {
        let x_1 = c_l_std_treemap_term_x7em_00_closed_2();
        let x_2 = c_l_std_treemap_term_x7em_00_closed_1();
        let x_3 = c_l_std_treemap_term_x7em_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_4 "Std.TreeMap.term_~m_._closed_4" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_5 "Std.TreeMap.term_~m_._closed_5" = {
        let x_1 = c_l_std_treemap_term_x7em_00_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_6 "Std.TreeMap.term_~m_._closed_6" = {
        let x_1 = s(" ~m ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_7 "Std.TreeMap.term_~m_._closed_7" = {
        let x_1 = c_l_std_treemap_term_x7em_00_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_8 "Std.TreeMap.term_~m_._closed_8" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_treemap_term_x7em_00_closed_9 "Std.TreeMap.term_~m_._closed_9" = {
        let x_1 = c_l_std_treemap_term_x7em_00_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
