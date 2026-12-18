//! Std/Data/DTreeMap/Internal/Balancing.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.tacticTree_tac", module = "Std.Data.DTreeMap.Internal.Balancing")] pub c_l_std_dtreemap_internal_impl_tactictree_tac "Std.DTreeMap.Internal.Impl.tacticTree_tac" = {
        let x_1 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_8();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_0 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_1 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_1" = {
        let x_1 = s("DTreeMap");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_2 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_2" = {
        let x_1 = s("Internal");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_3 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_3" = {
        let x_1 = s("Impl");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_4 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_4" = {
        let x_1 = s("tacticTree_tac");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_5 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_5" = {
        let x_1 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_4();
        let x_2 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_3();
        let x_3 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_2();
        let x_4 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_1();
        let x_5 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_0();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_6 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_6" = {
        let x_1 = s("tree_tac");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_7 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_7" = {
        let x_1 = 0u8;
        let x_2 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_6();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_tactictree_tac_closed_8 "Std.DTreeMap.Internal.Impl.tacticTree_tac._closed_8" = {
        let x_1 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_7();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_5();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.term✓", module = "Std.Data.DTreeMap.Internal.Balancing")] pub c_l_std_dtreemap_internal_impl_term_u2713 "Std.DTreeMap.Internal.Impl.term✓" = {
        let x_1 = c_l_std_dtreemap_internal_impl_term_u2713_closed_4();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_term_u2713_closed_0 "Std.DTreeMap.Internal.Impl.term✓._closed_0" = {
        let x_1 = s("term✓");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_term_u2713_closed_1 "Std.DTreeMap.Internal.Impl.term✓._closed_1" = {
        let x_1 = c_l_std_dtreemap_internal_impl_term_u2713_closed_0();
        let x_2 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_3();
        let x_3 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_2();
        let x_4 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_1();
        let x_5 = c_l_std_dtreemap_internal_impl_tactictree_tac_closed_0();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_term_u2713_closed_2 "Std.DTreeMap.Internal.Impl.term✓._closed_2" = {
        let x_1 = s("✓");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_term_u2713_closed_3 "Std.DTreeMap.Internal.Impl.term✓._closed_3" = {
        let x_1 = c_l_std_dtreemap_internal_impl_term_u2713_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_internal_impl_term_u2713_closed_4 "Std.DTreeMap.Internal.Impl.term✓._closed_4" = {
        let x_1 = c_l_std_dtreemap_internal_impl_term_u2713_closed_3();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_dtreemap_internal_impl_term_u2713_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
