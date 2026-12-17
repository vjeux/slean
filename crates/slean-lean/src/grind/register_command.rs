//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr8(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj, a7: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr8";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.registerGrindAttr", module = "Lean.Meta.Tactic.Grind.RegisterCommand")] pub c_l_lean_parser_command_registergrindattr "Lean.Parser.Command.registerGrindAttr" = {
        let v1327_x_1 = s("ident");
        let v1328_x_1 = f_l_lean_name_mkstr1(v1327_x_1.clone());
        let v1329_x_1 = ctor(0, [v1328_x_1.clone()], 0).finish();
        let v1323_x_1 = s("register_grind_attr");
        let v1324_x_1 = ctor(5, [v1323_x_1.clone()], 0).finish();
        let v1319_x_1 = s("docComment");
        let v1320_x_1 = f_l_lean_name_mkstr1(v1319_x_1.clone());
        let v1321_x_1 = ctor(0, [v1320_x_1.clone()], 0).finish();
        let v1317_x_1 = s("optional");
        let v1321_x_2 = f_l_lean_name_mkstr1(v1317_x_1.clone());
        let v1324_x_2 = ctor(1, [v1321_x_2.clone(), v1321_x_1.clone()], 0).finish();
        let v1324_x_3 = c_l_lean_parser_command_registergrindattr_closed_9();
        let v1329_x_2 = ctor(2, [v1324_x_3.clone(), v1324_x_2.clone(), v1324_x_1.clone()], 0).finish();
        let v1329_x_3 = c_l_lean_parser_command_registergrindattr_closed_9();
        let v1330_x_1 = ctor(2, [v1329_x_3.clone(), v1329_x_2.clone(), v1329_x_1.clone()], 0).finish();
        let v1330_x_2 = nat(1022);
        let v1335_x_1 = s("registerGrindAttr");
        let v1335_x_2 = s("Command");
        let v1335_x_3 = s("Parser");
        let v1335_x_4 = s("_root_");
        let v1335_x_5 = s("Grind");
        let v1335_x_6 = s("Meta");
        let v1335_x_7 = s("Lean");
        let v1330_x_3 = f_l_lean_name_mkstr8(v1335_x_7.clone(), v1335_x_6.clone(), v1335_x_5.clone(), v1335_x_4.clone(), v1335_x_7.clone(), v1335_x_3.clone(), v1335_x_2.clone(), v1335_x_1.clone());
        ctor(3, [v1330_x_3.clone(), v1330_x_2.clone(), v1330_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_registergrindattr_closed_9 "Lean.Parser.Command.registerGrindAttr._closed_9" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
