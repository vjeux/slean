//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.Do.mgoalHyp", module = "Std.Tactic.Do.ProofMode")] pub c_l_std_tactic_do_mgoalhyp "Std.Tactic.Do.mgoalHyp" = {
        let v6971_x_1 = c_l_std_tactic_do_mgoalhyp_closed_15();
        let v6967_x_1 = s(" : ");
        let v6968_x_1 = ctor(5, [v6967_x_1.clone()], 0).finish();
        let v6976_x_1 = s("ident");
        let v6977_x_1 = f_l_lean_name_mkstr1(v6976_x_1.clone());
        let v6968_x_2 = ctor(0, [v6977_x_1.clone()], 0).finish();
        let v6968_x_3 = c_l_std_tactic_do_mgoalhyp_closed_6();
        let v6971_x_2 = ctor(2, [v6968_x_3.clone(), v6968_x_2.clone(), v6968_x_1.clone()], 0).finish();
        let v6971_x_3 = c_l_std_tactic_do_mgoalhyp_closed_6();
        let v6972_x_1 = ctor(2, [v6971_x_3.clone(), v6971_x_2.clone(), v6971_x_1.clone()], 0).finish();
        let v6973_x_1 = c_l_std_tactic_do_mgoalhyp_closed_0();
        let v6973_x_2 = c_l_std_tactic_do_mgoalhyp_closed_3();
        let v6973_x_3 = c_l_std_tactic_do_mgoalhyp_closed_2();
        let v6973_x_4 = c_l_std_tactic_do_mgoalhyp_closed_1();
        let v6972_x_2 = f_l_lean_name_mkstr4(v6973_x_4.clone(), v6973_x_3.clone(), v6973_x_2.clone(), v6973_x_1.clone());
        let v6972_x_3 = c_l_std_tactic_do_mgoalhyp_closed_0();
        ctor(9, [v6972_x_3.clone(), v6972_x_2.clone(), v6972_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalhyp_closed_0 "Std.Tactic.Do.mgoalHyp._closed_0" = { s("mgoalHyp") } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalhyp_closed_1 "Std.Tactic.Do.mgoalHyp._closed_1" = { s("Std") } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalhyp_closed_15 "Std.Tactic.Do.mgoalHyp._closed_15" = {
        let x_1 = nat(0);
        let v6970_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v6970_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalhyp_closed_2 "Std.Tactic.Do.mgoalHyp._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalhyp_closed_3 "Std.Tactic.Do.mgoalHyp._closed_3" = { s("Do") } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalhyp_closed_6 "Std.Tactic.Do.mgoalHyp._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.Do.mgoalStx", module = "Std.Tactic.Do.ProofMode")] pub c_l_std_tactic_do_mgoalstx "Std.Tactic.Do.mgoalStx" = {
        let v6984_x_1 = c_l_std_tactic_do_mgoalhyp_closed_15();
        let v6982_x_1 = s("⊢ₛ ");
        let v6983_x_1 = ctor(5, [v6982_x_1.clone()], 0).finish();
        let v6983_x_2 = c_l_std_tactic_do_mgoalstx_closed_8();
        let v6983_x_3 = c_l_std_tactic_do_mgoalhyp_closed_6();
        let v6984_x_2 = ctor(2, [v6983_x_3.clone(), v6983_x_2.clone(), v6983_x_1.clone()], 0).finish();
        let v6984_x_3 = c_l_std_tactic_do_mgoalhyp_closed_6();
        let v6985_x_1 = ctor(2, [v6984_x_3.clone(), v6984_x_2.clone(), v6984_x_1.clone()], 0).finish();
        let v6985_x_2 = c_l_std_tactic_do_mgoalstx_closed_5();
        let v6986_x_1 = ctor(1, [v6985_x_2.clone(), v6985_x_1.clone()], 0).finish();
        let v6993_x_1 = c_l_std_tactic_do_mgoalhyp();
        let v6993_x_2 = c_l_std_tactic_do_mgoalstx_closed_8();
        let v6993_x_3 = c_l_std_tactic_do_mgoalhyp_closed_6();
        let v6979_x_1 = ctor(2, [v6993_x_3.clone(), v6993_x_2.clone(), v6993_x_1.clone()], 0).finish();
        let v6979_x_2 = c_l_std_tactic_do_mgoalstx_closed_5();
        let v6980_x_1 = ctor(1, [v6979_x_2.clone(), v6979_x_1.clone()], 0).finish();
        let v6989_x_1 = s("many");
        let v6980_x_2 = f_l_lean_name_mkstr1(v6989_x_1.clone());
        let v6986_x_2 = ctor(1, [v6980_x_2.clone(), v6980_x_1.clone()], 0).finish();
        let v6986_x_3 = c_l_std_tactic_do_mgoalhyp_closed_6();
        let v6987_x_1 = ctor(2, [v6986_x_3.clone(), v6986_x_2.clone(), v6986_x_1.clone()], 0).finish();
        let v6978_x_1 = c_l_std_tactic_do_mgoalstx_closed_0();
        let v6978_x_2 = c_l_std_tactic_do_mgoalhyp_closed_3();
        let v6978_x_3 = c_l_std_tactic_do_mgoalhyp_closed_2();
        let v6978_x_4 = c_l_std_tactic_do_mgoalhyp_closed_1();
        let v6987_x_2 = f_l_lean_name_mkstr4(v6978_x_4.clone(), v6978_x_3.clone(), v6978_x_2.clone(), v6978_x_1.clone());
        let v6987_x_3 = c_l_std_tactic_do_mgoalstx_closed_0();
        ctor(9, [v6987_x_3.clone(), v6987_x_2.clone(), v6987_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalstx_closed_0 "Std.Tactic.Do.mgoalStx._closed_0" = { s("mgoalStx") } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalstx_closed_5 "Std.Tactic.Do.mgoalStx._closed_5" = { let x_1 = s("ppDedent"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_tactic_do_mgoalstx_closed_8 "Std.Tactic.Do.mgoalStx._closed_8" = {
        let v6992_x_1 = s("ppLine");
        let x_1 = f_l_lean_name_mkstr1(v6992_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
}
