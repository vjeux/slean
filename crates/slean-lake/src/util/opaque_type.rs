//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.hydrateOpaqueTypeCmd", module = "Lake.Util.OpaqueType")] pub c_l_lake_hydrateopaquetypecmd "Lake.hydrateOpaqueTypeCmd" = {
        let v176_x_1 = c_l_lake_nonemptytypecmd_closed_21();
        let v176_x_2 = c_l_lake_nonemptytypecmd_closed_24();
        let v177_x_1 = ctor(1, [v176_x_2.clone(), v176_x_1.clone()], 0).finish();
        let v175_x_1 = c_l_lake_nonemptytypecmd_closed_21();
        let v174_x_1 = c_l_lake_nonemptytypecmd_closed_21();
        let v172_x_1 = s("hydrate_opaque_type ");
        let v173_x_1 = ctor(5, [v172_x_1.clone()], 0).finish();
        let v173_x_2 = c_l_lake_nonemptytypecmd_closed_14();
        let v173_x_3 = c_l_lake_nonemptytypecmd_closed_4();
        let v174_x_2 = ctor(2, [v173_x_3.clone(), v173_x_2.clone(), v173_x_1.clone()], 0).finish();
        let v174_x_3 = c_l_lake_nonemptytypecmd_closed_4();
        let v175_x_2 = ctor(2, [v174_x_3.clone(), v174_x_2.clone(), v174_x_1.clone()], 0).finish();
        let v175_x_3 = c_l_lake_nonemptytypecmd_closed_4();
        let v177_x_2 = ctor(2, [v175_x_3.clone(), v175_x_2.clone(), v175_x_1.clone()], 0).finish();
        let v177_x_3 = c_l_lake_nonemptytypecmd_closed_4();
        let v178_x_1 = ctor(2, [v177_x_3.clone(), v177_x_2.clone(), v177_x_1.clone()], 0).finish();
        let v178_x_2 = nat(1022);
        let v170_x_1 = s("hydrateOpaqueTypeCmd");
        let v170_x_2 = c_l_lake_nonemptytypecmd_closed_0();
        let v178_x_3 = f_l_lean_name_mkstr2(v170_x_2.clone(), v170_x_1.clone());
        ctor(3, [v178_x_3.clone(), v178_x_2.clone(), v178_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.nonemptyTypeCmd", module = "Lake.Util.OpaqueType")] pub c_l_lake_nonemptytypecmd "Lake.nonemptyTypeCmd" = {
        let v334_x_1 = s("binder");
        let v334_x_2 = c_l_lake_nonemptytypecmd_closed_0();
        let v335_x_1 = f_l_lean_name_mkstr2(v334_x_2.clone(), v334_x_1.clone());
        let v336_x_1 = ctor(8, [v335_x_1.clone()], 0).finish();
        let v336_x_2 = c_l_lake_nonemptytypecmd_closed_24();
        let v337_x_1 = ctor(1, [v336_x_2.clone(), v336_x_1.clone()], 0).finish();
        let v331_x_1 = c_l_lake_nonemptytypecmd_closed_21();
        let v326_x_1 = s("nonempty_type ");
        let v327_x_1 = ctor(5, [v326_x_1.clone()], 0).finish();
        let v324_x_1 = c_l_lake_nonemptytypecmd_closed_14();
        let v342_x_1 = s("docComment");
        let v343_x_1 = f_l_lean_name_mkstr1(v342_x_1.clone());
        let v320_x_1 = ctor(0, [v343_x_1.clone()], 0).finish();
        let v320_x_2 = c_l_lake_nonemptytypecmd_closed_6();
        let v324_x_2 = ctor(1, [v320_x_2.clone(), v320_x_1.clone()], 0).finish();
        let v324_x_3 = c_l_lake_nonemptytypecmd_closed_4();
        let v327_x_2 = ctor(2, [v324_x_3.clone(), v324_x_2.clone(), v324_x_1.clone()], 0).finish();
        let v327_x_3 = c_l_lake_nonemptytypecmd_closed_4();
        let v331_x_2 = ctor(2, [v327_x_3.clone(), v327_x_2.clone(), v327_x_1.clone()], 0).finish();
        let v331_x_3 = c_l_lake_nonemptytypecmd_closed_4();
        let v337_x_2 = ctor(2, [v331_x_3.clone(), v331_x_2.clone(), v331_x_1.clone()], 0).finish();
        let v337_x_3 = c_l_lake_nonemptytypecmd_closed_4();
        let v339_x_1 = ctor(2, [v337_x_3.clone(), v337_x_2.clone(), v337_x_1.clone()], 0).finish();
        let v339_x_2 = nat(1022);
        let v329_x_1 = s("nonemptyTypeCmd");
        let v329_x_2 = c_l_lake_nonemptytypecmd_closed_0();
        let v339_x_3 = f_l_lean_name_mkstr2(v329_x_2.clone(), v329_x_1.clone());
        ctor(3, [v339_x_3.clone(), v339_x_2.clone(), v339_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_nonemptytypecmd_closed_0 "Lake.nonemptyTypeCmd._closed_0" = { s("Lake") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_nonemptytypecmd_closed_14 "Lake.nonemptyTypeCmd._closed_14" = {
        let v322_x_1 = s("visibility");
        let v323_x_1 = f_l_lean_name_mkstr1(v322_x_1.clone());
        let x_1 = ctor(0, [v323_x_1.clone()], 0).finish();
        let x_2 = c_l_lake_nonemptytypecmd_closed_6();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_nonemptytypecmd_closed_21 "Lake.nonemptyTypeCmd._closed_21" = {
        let v330_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v330_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_nonemptytypecmd_closed_24 "Lake.nonemptyTypeCmd._closed_24" = { let x_1 = s("many"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lake_nonemptytypecmd_closed_4 "Lake.nonemptyTypeCmd._closed_4" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lake_nonemptytypecmd_closed_6 "Lake.nonemptyTypeCmd._closed_6" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
