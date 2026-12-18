//! Std/Data/DTreeMap/Raw/Slice.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRccSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceablerccslice_auto_1 "Std.DTreeMap.Raw.instSliceableRccSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRciSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceablercislice_auto_1 "Std.DTreeMap.Raw.instSliceableRciSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRcoSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceablercoslice_auto_1 "Std.DTreeMap.Raw.instSliceableRcoSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRicSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceablericslice_auto_1 "Std.DTreeMap.Raw.instSliceableRicSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceableriislice_auto_1 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_0 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_1 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_1" = {
        let x_1 = s("Parser");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_10 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_10" = {
        let x_1 = s("exact");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_11 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_11" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_10();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_2();
        let x_3 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_1();
        let x_4 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_12 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_12" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_10();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_13 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_13" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_12();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_14 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_14" = {
        let x_1 = s("compare");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_15 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_15" = {
        let x_1 = boxed(7);
        let x_2 = boxed(0);
        let x_3 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_14();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_16 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_16" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_14();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_17 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_17" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_16();
        let x_3 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_15();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_18 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_18" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_17();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_13();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_19 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_19" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_18();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_11();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_2 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_2" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_20 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_20" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_19();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_21 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_21" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_20();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_22 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_22" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_21();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_23 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_23" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_22();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_7();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_24 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_24" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_23();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_25" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_24();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_4();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_3 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_3" = {
        let x_1 = s("tacticSeq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_4 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_4" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_3();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_2();
        let x_3 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_1();
        let x_4 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_5 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_5" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_6 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_6" = {
        let x_1 = s("tacticSeq1Indented");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_7 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_7" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_6();
        let x_2 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_2();
        let x_3 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_1();
        let x_4 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_8 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_8" = {
        let x_1 = s("null");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_9 "Std.DTreeMap.Raw.instSliceableRiiSlice._auto_1._closed_9" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRioSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceablerioslice_auto_1 "Std.DTreeMap.Raw.instSliceableRioSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRocSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceablerocslice_auto_1 "Std.DTreeMap.Raw.instSliceableRocSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRoiSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceableroislice_auto_1 "Std.DTreeMap.Raw.instSliceableRoiSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.instSliceableRooSlice._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_instsliceablerooslice_auto_1 "Std.DTreeMap.Raw.instSliceableRooSlice._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_rcc._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_rcc_auto_1 "Std.DTreeMap.Raw.toList_rcc._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_rci._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_rci_auto_1 "Std.DTreeMap.Raw.toList_rci._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_rco._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_rco_auto_1 "Std.DTreeMap.Raw.toList_rco._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_ric._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_ric_auto_1 "Std.DTreeMap.Raw.toList_ric._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_rii._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_rii_auto_1 "Std.DTreeMap.Raw.toList_rii._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_rio._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_rio_auto_1 "Std.DTreeMap.Raw.toList_rio._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_roc._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_roc_auto_1 "Std.DTreeMap.Raw.toList_roc._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_roi._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_roi_auto_1 "Std.DTreeMap.Raw.toList_roi._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.toList_roo._auto_1", module = "Std.Data.DTreeMap.Raw.Slice")] pub c_l_std_dtreemap_raw_tolist_roo_auto_1 "Std.DTreeMap.Raw.toList_roo._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_instsliceableriislice_auto_1_closed_25();
        x_1
    } }
}
