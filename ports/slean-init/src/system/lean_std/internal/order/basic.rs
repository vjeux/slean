//! The closed constants of the Lean module this file stands for (spec 016).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::global! {
        pub static G_L_LEAN_EXPLICITBINDERS: lean_obj::Obj = "l_Lean_explicitBinders";
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_3 "Lean.Order.«term_⊓_»._closed_3" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Order.term⊤", module = "Std.Internal.Order.Basic")] pub c_l_lean_order_term_u22a4 "Lean.Order.«term⊤»" = {
        let v1346_x_1 = s("⊤");
        let v1347_x_1 = ctor(5, [v1346_x_1.clone()], 0).finish();
        let v1347_x_2 = nat(1024);
        let v1344_x_1 = s("term⊤");
        let v1344_x_2 = c_l_lean_order_term_u22a4_closed_1();
        let v1344_x_3 = c_l_lean_order_term_u22a4_closed_0();
        let v1347_x_3 = f_l_lean_name_mkstr3(v1344_x_3.clone(), v1344_x_2.clone(), v1344_x_1.clone());
        ctor(3, [v1347_x_3.clone(), v1347_x_2.clone(), v1347_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u22a4_closed_0 "Lean.Order.«term⊤»._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u22a4_closed_1 "Lean.Order.«term⊤»._closed_1" = { s("Order") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Order.term⨅_,_", module = "Std.Internal.Order.Basic")] pub c_l_lean_order_term_u2a05_x2c "Lean.Order.«term⨅_,_»" = {
        let v1356_x_1 = c_l_lean_order_term_u2a05_x2c_00_closed_8();
        let v1355_x_1 = c_l_lean_order_term_u2a05_x2c_00_closed_6();
        let v1353_x_1 = G_L_LEAN_EXPLICITBINDERS.get().clone();
        let v1352_x_1 = s("⨅ ");
        let v1353_x_2 = ctor(5, [v1352_x_1.clone()], 0).finish();
        let v1353_x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let v1355_x_2 = ctor(2, [v1353_x_3.clone(), v1353_x_2.clone(), v1353_x_1.clone()], 0).finish();
        let v1355_x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let v1356_x_2 = ctor(2, [v1355_x_3.clone(), v1355_x_2.clone(), v1355_x_1.clone()], 0).finish();
        let v1356_x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let v1350_x_1 = ctor(2, [v1356_x_3.clone(), v1356_x_2.clone(), v1356_x_1.clone()], 0).finish();
        let v1350_x_2 = nat(1022);
        let v1349_x_1 = s("term⨅_,_");
        let v1349_x_2 = c_l_lean_order_term_u22a4_closed_1();
        let v1349_x_3 = c_l_lean_order_term_u22a4_closed_0();
        let v1350_x_3 = f_l_lean_name_mkstr3(v1349_x_3.clone(), v1349_x_2.clone(), v1349_x_1.clone());
        ctor(3, [v1350_x_3.clone(), v1350_x_2.clone(), v1350_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2a05_x2c_00_closed_6 "Lean.Order.«term⨅_,_»._closed_6" = { let x_1 = s(", "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2a05_x2c_00_closed_8 "Lean.Order.«term⨅_,_»._closed_8" = {
        let x_1 = nat(0);
        let v1342_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v1342_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Order.term⨆_,_", module = "Std.Internal.Order.Basic")] pub c_l_lean_order_term_u2a06_x2c "Lean.Order.«term⨆_,_»" = {
        let v1363_x_1 = c_l_lean_order_term_u2a05_x2c_00_closed_8();
        let v1362_x_1 = c_l_lean_order_term_u2a05_x2c_00_closed_6();
        let v1361_x_1 = G_L_LEAN_EXPLICITBINDERS.get().clone();
        let v1360_x_1 = s("⨆ ");
        let v1361_x_2 = ctor(5, [v1360_x_1.clone()], 0).finish();
        let v1361_x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let v1362_x_2 = ctor(2, [v1361_x_3.clone(), v1361_x_2.clone(), v1361_x_1.clone()], 0).finish();
        let v1362_x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let v1363_x_2 = ctor(2, [v1362_x_3.clone(), v1362_x_2.clone(), v1362_x_1.clone()], 0).finish();
        let v1363_x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let v1364_x_1 = ctor(2, [v1363_x_3.clone(), v1363_x_2.clone(), v1363_x_1.clone()], 0).finish();
        let v1364_x_2 = nat(1022);
        let v1358_x_1 = s("term⨆_,_");
        let v1358_x_2 = c_l_lean_order_term_u22a4_closed_1();
        let v1358_x_3 = c_l_lean_order_term_u22a4_closed_0();
        let v1364_x_3 = f_l_lean_name_mkstr3(v1358_x_3.clone(), v1358_x_2.clone(), v1358_x_1.clone());
        ctor(3, [v1364_x_3.clone(), v1364_x_2.clone(), v1364_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Order.instCompleteLatticeProp", module = "Std.Internal.Order.Basic")] pub c_l_std_internal_order_instcompletelatticeprop "Std.Internal.Order.instCompleteLatticeProp" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Order.instPartialOrderProp", module = "Std.Internal.Order.Basic")] pub c_l_std_internal_order_instpartialorderprop "Std.Internal.Order.instPartialOrderProp" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Order.term_⇨_", module = "Std.Internal.Order.Basic")] pub c_l_lean_order_term_u21e8 "Lean.Order.«term_⇨_»" = {
        let x_1 = c_l_lean_order_term_u21e8_00_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u21e8_00_closed_0 "Lean.Order.«term_⇨_»._closed_0" = {
        let x_1 = s("term_⇨_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u21e8_00_closed_1 "Lean.Order.«term_⇨_»._closed_1" = {
        let x_1 = c_l_lean_order_term_u21e8_00_closed_0();
        let x_2 = c_l_lean_order_term_u22a4_closed_1();
        let x_3 = c_l_lean_order_term_u22a4_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u21e8_00_closed_2 "Lean.Order.«term_⇨_»._closed_2" = {
        let x_1 = s(" ⇨ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u21e8_00_closed_3 "Lean.Order.«term_⇨_»._closed_3" = {
        let x_1 = c_l_lean_order_term_u21e8_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u21e8_00_closed_4 "Lean.Order.«term_⇨_»._closed_4" = {
        let x_1 = boxed(60);
        let x_2 = c_l_lean_order_term_u2293_00_closed_7();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u21e8_00_closed_5 "Lean.Order.«term_⇨_»._closed_5" = {
        let x_1 = c_l_lean_order_term_u21e8_00_closed_4();
        let x_2 = c_l_lean_order_term_u21e8_00_closed_3();
        let x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u21e8_00_closed_6 "Lean.Order.«term_⇨_»._closed_6" = {
        let x_1 = c_l_lean_order_term_u21e8_00_closed_5();
        let x_2 = boxed(61);
        let x_3 = boxed(60);
        let x_4 = c_l_lean_order_term_u21e8_00_closed_1();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Order.term_⊓_", module = "Std.Internal.Order.Basic")] pub c_l_lean_order_term_u2293 "Lean.Order.«term_⊓_»" = {
        let x_1 = c_l_lean_order_term_u2293_00_closed_10();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_0 "Lean.Order.«term_⊓_»._closed_0" = {
        let x_1 = s("term_⊓_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_1 "Lean.Order.«term_⊓_»._closed_1" = {
        let x_1 = c_l_lean_order_term_u2293_00_closed_0();
        let x_2 = c_l_lean_order_term_u22a4_closed_1();
        let x_3 = c_l_lean_order_term_u22a4_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_10 "Lean.Order.«term_⊓_»._closed_10" = {
        let x_1 = c_l_lean_order_term_u2293_00_closed_9();
        let x_2 = boxed(70);
        let x_3 = c_l_lean_order_term_u2293_00_closed_1();
        let x_4 = ctor(4, [x_3.clone(), x_2.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_2 "Lean.Order.«term_⊓_»._closed_2" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_4 "Lean.Order.«term_⊓_»._closed_4" = {
        let x_1 = s(" ⊓ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_5 "Lean.Order.«term_⊓_»._closed_5" = {
        let x_1 = c_l_lean_order_term_u2293_00_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_6 "Lean.Order.«term_⊓_»._closed_6" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_7 "Lean.Order.«term_⊓_»._closed_7" = {
        let x_1 = c_l_lean_order_term_u2293_00_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_8 "Lean.Order.«term_⊓_»._closed_8" = {
        let x_1 = boxed(71);
        let x_2 = c_l_lean_order_term_u2293_00_closed_7();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2293_00_closed_9 "Lean.Order.«term_⊓_»._closed_9" = {
        let x_1 = c_l_lean_order_term_u2293_00_closed_8();
        let x_2 = c_l_lean_order_term_u2293_00_closed_5();
        let x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Order.term_⊔_", module = "Std.Internal.Order.Basic")] pub c_l_lean_order_term_u2294 "Lean.Order.«term_⊔_»" = {
        let x_1 = c_l_lean_order_term_u2294_00_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2294_00_closed_0 "Lean.Order.«term_⊔_»._closed_0" = {
        let x_1 = s("term_⊔_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2294_00_closed_1 "Lean.Order.«term_⊔_»._closed_1" = {
        let x_1 = c_l_lean_order_term_u2294_00_closed_0();
        let x_2 = c_l_lean_order_term_u22a4_closed_1();
        let x_3 = c_l_lean_order_term_u22a4_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2294_00_closed_2 "Lean.Order.«term_⊔_»._closed_2" = {
        let x_1 = s(" ⊔ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2294_00_closed_3 "Lean.Order.«term_⊔_»._closed_3" = {
        let x_1 = c_l_lean_order_term_u2294_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2294_00_closed_4 "Lean.Order.«term_⊔_»._closed_4" = {
        let x_1 = boxed(66);
        let x_2 = c_l_lean_order_term_u2293_00_closed_7();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2294_00_closed_5 "Lean.Order.«term_⊔_»._closed_5" = {
        let x_1 = c_l_lean_order_term_u2294_00_closed_4();
        let x_2 = c_l_lean_order_term_u2294_00_closed_3();
        let x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u2294_00_closed_6 "Lean.Order.«term_⊔_»._closed_6" = {
        let x_1 = c_l_lean_order_term_u2294_00_closed_5();
        let x_2 = boxed(65);
        let x_3 = c_l_lean_order_term_u2294_00_closed_1();
        let x_4 = ctor(4, [x_3.clone(), x_2.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Order.term⌜_⌝", module = "Std.Internal.Order.Basic")] pub c_l_lean_order_term_u231c_u231d "Lean.Order.«term⌜_⌝»" = {
        let x_1 = c_l_lean_order_term_u231c_u231d_closed_8();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_0 "Lean.Order.«term⌜_⌝»._closed_0" = {
        let x_1 = s("term⌜_⌝");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_1 "Lean.Order.«term⌜_⌝»._closed_1" = {
        let x_1 = c_l_lean_order_term_u231c_u231d_closed_0();
        let x_2 = c_l_lean_order_term_u22a4_closed_1();
        let x_3 = c_l_lean_order_term_u22a4_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_2 "Lean.Order.«term⌜_⌝»._closed_2" = {
        let x_1 = s("⌜");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_3 "Lean.Order.«term⌜_⌝»._closed_3" = {
        let x_1 = c_l_lean_order_term_u231c_u231d_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_4 "Lean.Order.«term⌜_⌝»._closed_4" = {
        let x_1 = c_l_lean_order_term_u2a05_x2c_00_closed_8();
        let x_2 = c_l_lean_order_term_u231c_u231d_closed_3();
        let x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_5 "Lean.Order.«term⌜_⌝»._closed_5" = {
        let x_1 = s("⌝");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_6 "Lean.Order.«term⌜_⌝»._closed_6" = {
        let x_1 = c_l_lean_order_term_u231c_u231d_closed_5();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_7 "Lean.Order.«term⌜_⌝»._closed_7" = {
        let x_1 = c_l_lean_order_term_u231c_u231d_closed_6();
        let x_2 = c_l_lean_order_term_u231c_u231d_closed_4();
        let x_3 = c_l_lean_order_term_u2293_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_order_term_u231c_u231d_closed_8 "Lean.Order.«term⌜_⌝»._closed_8" = {
        let x_1 = c_l_lean_order_term_u231c_u231d_closed_7();
        let x_2 = boxed(1024);
        let x_3 = c_l_lean_order_term_u231c_u231d_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
