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
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.grindAnnotated", module = "Init.Grind.Annotated")] pub c_l_lean_parser_command_grindannotated "Lean.Parser.Command.grindAnnotated" = {
        let v1810_x_1 = s("str");
        let v1811_x_1 = f_l_lean_name_mkstr1(v1810_x_1.clone());
        let v1812_x_1 = ctor(0, [v1811_x_1.clone()], 0).finish();
        let v1820_x_1 = s("grind_annotated");
        let v1812_x_2 = ctor(5, [v1820_x_1.clone()], 0).finish();
        let v1818_x_1 = s("andthen");
        let v1812_x_3 = f_l_lean_name_mkstr1(v1818_x_1.clone());
        let v1813_x_1 = ctor(2, [v1812_x_3.clone(), v1812_x_2.clone(), v1812_x_1.clone()], 0).finish();
        let v1813_x_2 = nat(1022);
        let v1816_x_1 = s("grindAnnotated");
        let v1816_x_2 = s("Command");
        let v1816_x_3 = s("Parser");
        let v1816_x_4 = s("Lean");
        let v1813_x_3 = f_l_lean_name_mkstr4(v1816_x_4.clone(), v1816_x_3.clone(), v1816_x_2.clone(), v1816_x_1.clone());
        ctor(3, [v1813_x_3.clone(), v1813_x_2.clone(), v1813_x_1.clone()], 0).finish()
    } }
}
