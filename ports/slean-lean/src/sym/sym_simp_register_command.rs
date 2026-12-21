//! `Lean.Meta.Sym.Simp.RegisterCommand` (src/Lean/Meta/Sym/Simp/RegisterCommand.lean): the
//! `register_sym_simp_attr` macro's expander, its quotation the compiled one's tree (`namespace
//! Lean.Meta.Sym.Simp`), run in the macro's context: source information from its reference,
//! identifiers under its main module and macro scope. Ported by compiler-ir (kernel-perf's
//! link-check slice).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.registerSymSimpAttr", module = "Lean.Meta.Sym.Simp.RegisterCommand")] pub c_l_lean_parser_command_registersymsimpattr "Lean.Parser.Command.registerSymSimpAttr" = {
        let v1399_x_1 = s("ident");
        let v1401_x_1 = f_l_lean_name_mkstr1(v1399_x_1.clone());
        let v1402_x_1 = ctor(0, [v1401_x_1.clone()], 0).finish();
        let v1396_x_1 = s("register_sym_simp_attr");
        let v1397_x_1 = ctor(5, [v1396_x_1.clone()], 0).finish();
        let v1392_x_1 = s("docComment");
        let v1393_x_1 = f_l_lean_name_mkstr1(v1392_x_1.clone());
        let v1394_x_1 = ctor(0, [v1393_x_1.clone()], 0).finish();
        let v1390_x_1 = s("optional");
        let v1394_x_2 = f_l_lean_name_mkstr1(v1390_x_1.clone());
        let v1397_x_2 = ctor(1, [v1394_x_2.clone(), v1394_x_1.clone()], 0).finish();
        let v1397_x_3 = c_l_lean_parser_command_registersymsimpattr_closed_18();
        let v1402_x_2 = ctor(2, [v1397_x_3.clone(), v1397_x_2.clone(), v1397_x_1.clone()], 0).finish();
        let v1402_x_3 = c_l_lean_parser_command_registersymsimpattr_closed_18();
        let v1403_x_1 = ctor(2, [v1402_x_3.clone(), v1402_x_2.clone(), v1402_x_1.clone()], 0).finish();
        let v1403_x_2 = nat(1022);
        let v1386_x_1 = s("registerSymSimpAttr");
        let v1384_x_1 = s("Command");
        let v1382_x_1 = s("Parser");
        let v1380_x_1 = c_l_lean_parser_command_registersymsimpattr_closed_0();
        let v1409_x_1 = s("_root_");
        let v1407_x_1 = s("Simp");
        let v1405_x_1 = s("Sym");
        let v1400_x_1 = s("Meta");
        let v1379_x_1 = c_l_lean_parser_command_registersymsimpattr_closed_0();
        let v1379_x_2 = boxed(0);
        let v1400_x_2 = f_l_lean_name_str_override(v1379_x_2.clone(), v1379_x_1.clone());
        let v1405_x_2 = f_l_lean_name_str_override(v1400_x_2.clone(), v1400_x_1.clone());
        let v1407_x_2 = f_l_lean_name_str_override(v1405_x_2.clone(), v1405_x_1.clone());
        let v1409_x_2 = f_l_lean_name_str_override(v1407_x_2.clone(), v1407_x_1.clone());
        let v1380_x_2 = f_l_lean_name_str_override(v1409_x_2.clone(), v1409_x_1.clone());
        let v1382_x_2 = f_l_lean_name_str_override(v1380_x_2.clone(), v1380_x_1.clone());
        let v1384_x_2 = f_l_lean_name_str_override(v1382_x_2.clone(), v1382_x_1.clone());
        let v1386_x_2 = f_l_lean_name_str_override(v1384_x_2.clone(), v1384_x_1.clone());
        let v1403_x_3 = f_l_lean_name_str_override(v1386_x_2.clone(), v1386_x_1.clone());
        ctor(3, [v1403_x_3.clone(), v1403_x_2.clone(), v1403_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_registersymsimpattr_closed_0 "Lean.Parser.Command.registerSymSimpAttr._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_registersymsimpattr_closed_18 "Lean.Parser.Command.registerSymSimpAttr._closed_18" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
