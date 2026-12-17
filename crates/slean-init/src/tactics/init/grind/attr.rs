//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_TACTIC_SIMPPOST: lean_obj::Obj = "l_Lean_Parser_Tactic_simpPost";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPPRE: lean_obj::Obj = "l_Lean_Parser_Tactic_simpPre";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind "Lean.Parser.Attr.grind" = {
        let v1375_x_1 = c_l_lean_parser_attr_grind_closed_4();
        let v1373_x_1 = 0u8;
        let v1373_x_2 = c_l_lean_parser_attr_grind_closed_0();
        let v1375_x_2 = ctor(6, [v1373_x_2.clone()], 1).u8(0, v1373_x_1).finish();
        let v1375_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1376_x_1 = ctor(2, [v1375_x_3.clone(), v1375_x_2.clone(), v1375_x_1.clone()], 0).finish();
        let v1376_x_2 = nat(1022);
        let v1372_x_1 = c_l_lean_parser_attr_grind_closed_0();
        let v1372_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1372_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1372_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1376_x_3 = f_l_lean_name_mkstr4(v1372_x_4.clone(), v1372_x_3.clone(), v1372_x_2.clone(), v1372_x_1.clone());
        ctor(3, [v1376_x_3.clone(), v1376_x_2.clone(), v1376_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_0 "Lean.Parser.Attr.grind._closed_0" = { s("grind") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_4 "Lean.Parser.Attr.grind._closed_4" = {
        let v1374_x_1 = c_l_lean_parser_attr_grindmod();
        let v1374_x_2 = c_l_lean_parser_attr_grindgen_closed_7();
        let v1374_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_1 = ctor(2, [v1374_x_3.clone(), v1374_x_2.clone(), v1374_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind_mod.quot", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind_mod_quot "Lean.Parser.Attr.grind_mod.quot" = {
        let v1378_x_1 = s(")");
        let v1379_x_1 = ctor(5, [v1378_x_1.clone()], 0).finish();
        let v1379_x_2 = c_l_lean_parser_attr_grind_mod_quot_closed_8();
        let v1379_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1380_x_1 = ctor(2, [v1379_x_3.clone(), v1379_x_2.clone(), v1379_x_1.clone()], 0).finish();
        let v1386_x_1 = s("`(grind_mod| ");
        let v1380_x_2 = ctor(5, [v1386_x_1.clone()], 0).finish();
        let v1380_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1381_x_1 = ctor(2, [v1380_x_3.clone(), v1380_x_2.clone(), v1380_x_1.clone()], 0).finish();
        let v1381_x_2 = nat(1024);
        let v1384_x_1 = c_l_lean_parser_attr_grind_mod_quot_closed_1();
        let v1384_x_2 = c_l_lean_parser_attr_grind_mod_quot_closed_3();
        let v1381_x_3 = f_l_lean_name_mkstr2(v1384_x_2.clone(), v1384_x_1.clone());
        let v1382_x_1 = ctor(3, [v1381_x_3.clone(), v1381_x_2.clone(), v1381_x_1.clone()], 0).finish();
        let v1382_x_2 = nat(1024);
        let v1383_x_1 = c_l_lean_parser_attr_grind_mod_quot_closed_1();
        let v1383_x_2 = s("Term");
        let v1383_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1383_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1382_x_3 = f_l_lean_name_mkstr4(v1383_x_4.clone(), v1383_x_3.clone(), v1383_x_2.clone(), v1383_x_1.clone());
        ctor(3, [v1382_x_3.clone(), v1382_x_2.clone(), v1382_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_mod_quot_closed_1 "Lean.Parser.Attr.grind_mod.quot._closed_1" = { s("quot") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_mod_quot_closed_3 "Lean.Parser.Attr.grind_mod.quot._closed_3" = { s("grind_mod") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_mod_quot_closed_8 "Lean.Parser.Attr.grind_mod.quot._closed_8" = {
        let x_1 = nat(0);
        let v1387_x_1 = c_l_lean_parser_attr_grind_mod_quot_closed_3();
        let x_2 = f_l_lean_name_mkstr1(v1387_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind!", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind_x21 "Lean.Parser.Attr.grind!" = {
        let v1391_x_1 = c_l_lean_parser_attr_grind_closed_4();
        let v1390_x_1 = 0u8;
        let v1390_x_2 = c_l_lean_parser_attr_grind_x21_closed_0();
        let v1391_x_2 = ctor(6, [v1390_x_2.clone()], 1).u8(0, v1390_x_1).finish();
        let v1391_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1392_x_1 = ctor(2, [v1391_x_3.clone(), v1391_x_2.clone(), v1391_x_1.clone()], 0).finish();
        let v1392_x_2 = nat(1022);
        let v1389_x_1 = c_l_lean_parser_attr_grind_x21_closed_0();
        let v1389_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1389_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1389_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1392_x_3 = f_l_lean_name_mkstr4(v1389_x_4.clone(), v1389_x_3.clone(), v1389_x_2.clone(), v1389_x_1.clone());
        ctor(3, [v1392_x_3.clone(), v1392_x_2.clone(), v1392_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_closed_0 "Lean.Parser.Attr.grind!._closed_0" = { s("grind!") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind!?", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind_x21_x3f "Lean.Parser.Attr.grind!?" = {
        let v1395_x_1 = c_l_lean_parser_attr_grind_closed_4();
        let v1394_x_1 = 0u8;
        let v1394_x_2 = c_l_lean_parser_attr_grind_x21_x3f_closed_0();
        let v1395_x_2 = ctor(6, [v1394_x_2.clone()], 1).u8(0, v1394_x_1).finish();
        let v1395_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1396_x_1 = ctor(2, [v1395_x_3.clone(), v1395_x_2.clone(), v1395_x_1.clone()], 0).finish();
        let v1396_x_2 = nat(1022);
        let v1393_x_1 = c_l_lean_parser_attr_grind_x21_x3f_closed_0();
        let v1393_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1393_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1393_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1396_x_3 = f_l_lean_name_mkstr4(v1393_x_4.clone(), v1393_x_3.clone(), v1393_x_2.clone(), v1393_x_1.clone());
        ctor(3, [v1396_x_3.clone(), v1396_x_2.clone(), v1396_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_x3f_closed_0 "Lean.Parser.Attr.grind!?._closed_0" = { s("grind!?") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind?", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind_x3f "Lean.Parser.Attr.grind?" = {
        let v1399_x_1 = c_l_lean_parser_attr_grind_closed_4();
        let v1398_x_1 = 0u8;
        let v1398_x_2 = c_l_lean_parser_attr_grind_x3f_closed_0();
        let v1399_x_2 = ctor(6, [v1398_x_2.clone()], 1).u8(0, v1398_x_1).finish();
        let v1399_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1400_x_1 = ctor(2, [v1399_x_3.clone(), v1399_x_2.clone(), v1399_x_1.clone()], 0).finish();
        let v1400_x_2 = nat(1022);
        let v1397_x_1 = c_l_lean_parser_attr_grind_x3f_closed_0();
        let v1397_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1397_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1397_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1400_x_3 = f_l_lean_name_mkstr4(v1397_x_4.clone(), v1397_x_3.clone(), v1397_x_2.clone(), v1397_x_1.clone());
        ctor(3, [v1400_x_3.clone(), v1400_x_2.clone(), v1400_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x3f_closed_0 "Lean.Parser.Attr.grind?._closed_0" = { s("grind?") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindBwd", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindbwd "Lean.Parser.Attr.grindBwd" = {
        let v1409_x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let v1406_x_1 = c_l_lean_parser_attr_grindeqbwd_closed_14();
        let v1405_x_1 = c_l_lean_parser_attr_grindeqbwd_closed_13();
        let v1405_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1406_x_2 = f_l_lean_name_mkstr2(v1405_x_2.clone(), v1405_x_1.clone());
        let v1406_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_13();
        let v1407_x_1 = ctor(9, [v1406_x_3.clone(), v1406_x_2.clone(), v1406_x_1.clone()], 0).finish();
        let v1404_x_1 = c_l_lean_parser_attr_grindeqbwd_closed_9();
        let v1403_x_1 = c_l_lean_parser_attr_grindeqbwd_closed_8();
        let v1403_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1404_x_2 = f_l_lean_name_mkstr2(v1403_x_2.clone(), v1403_x_1.clone());
        let v1404_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_8();
        let v1407_x_2 = ctor(9, [v1404_x_3.clone(), v1404_x_2.clone(), v1404_x_1.clone()], 0).finish();
        let v1407_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let v1408_x_1 = ctor(2, [v1407_x_3.clone(), v1407_x_2.clone(), v1407_x_1.clone()], 0).finish();
        let v1408_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let v1409_x_2 = ctor(1, [v1408_x_2.clone(), v1408_x_1.clone()], 0).finish();
        let v1409_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1402_x_1 = ctor(2, [v1409_x_3.clone(), v1409_x_2.clone(), v1409_x_1.clone()], 0).finish();
        let v1401_x_1 = c_l_lean_parser_attr_grindbwd_closed_0();
        let v1401_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1401_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1401_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1402_x_2 = f_l_lean_name_mkstr4(v1401_x_4.clone(), v1401_x_3.clone(), v1401_x_2.clone(), v1401_x_1.clone());
        let v1402_x_3 = c_l_lean_parser_attr_grindbwd_closed_0();
        ctor(9, [v1402_x_3.clone(), v1402_x_2.clone(), v1402_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_0 "Lean.Parser.Attr.grindBwd._closed_0" = { s("grindBwd") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_2 "Lean.Parser.Attr.grindBwd._closed_2" = { s("token") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindCases", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindcases "Lean.Parser.Attr.grindCases" = {
        let v1412_x_1 = c_l_lean_parser_attr_grindcases_closed_3();
        let v1410_x_1 = c_l_lean_parser_attr_grindcases_closed_0();
        let v1410_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1410_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1410_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1412_x_2 = f_l_lean_name_mkstr4(v1410_x_4.clone(), v1410_x_3.clone(), v1410_x_2.clone(), v1410_x_1.clone());
        let v1412_x_3 = c_l_lean_parser_attr_grindcases_closed_0();
        ctor(9, [v1412_x_3.clone(), v1412_x_2.clone(), v1412_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcases_closed_0 "Lean.Parser.Attr.grindCases._closed_0" = { s("grindCases") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcases_closed_3 "Lean.Parser.Attr.grindCases._closed_3" = { let x_1 = 0u8; let x_2 = s("cases"); ctor(6, [x_2.clone()], 1).u8(0, x_1).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindCasesEager", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindcaseseager "Lean.Parser.Attr.grindCasesEager" = {
        let v1415_x_1 = 0u8;
        let v1415_x_2 = s("eager");
        let v1416_x_1 = ctor(6, [v1415_x_2.clone()], 1).u8(0, v1415_x_1).finish();
        let v1416_x_2 = c_l_lean_parser_attr_grindcases_closed_3();
        let v1416_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1417_x_1 = ctor(2, [v1416_x_3.clone(), v1416_x_2.clone(), v1416_x_1.clone()], 0).finish();
        let v1417_x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let v1418_x_1 = ctor(1, [v1417_x_2.clone(), v1417_x_1.clone()], 0).finish();
        let v1413_x_1 = c_l_lean_parser_attr_grindcaseseager_closed_0();
        let v1413_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1413_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1413_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1418_x_2 = f_l_lean_name_mkstr4(v1413_x_4.clone(), v1413_x_3.clone(), v1413_x_2.clone(), v1413_x_1.clone());
        let v1418_x_3 = c_l_lean_parser_attr_grindcaseseager_closed_0();
        ctor(9, [v1418_x_3.clone(), v1418_x_2.clone(), v1418_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcaseseager_closed_0 "Lean.Parser.Attr.grindCasesEager._closed_0" = { s("grindCasesEager") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindDef", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grinddef "Lean.Parser.Attr.grindDef" = {
        let v1422_x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let v1428_x_1 = c_l_lean_parser_attr_grinddef_closed_6();
        let v1429_x_1 = ctor(5, [v1428_x_1.clone()], 0).finish();
        let v1427_x_1 = c_l_lean_parser_attr_grinddef_closed_6();
        let v1427_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1429_x_2 = f_l_lean_name_mkstr2(v1427_x_2.clone(), v1427_x_1.clone());
        let v1429_x_3 = c_l_lean_parser_attr_grinddef_closed_6();
        let v1420_x_1 = ctor(9, [v1429_x_3.clone(), v1429_x_2.clone(), v1429_x_1.clone()], 0).finish();
        let v1425_x_1 = c_l_lean_parser_attr_grinddef_closed_2();
        let v1426_x_1 = ctor(5, [v1425_x_1.clone()], 0).finish();
        let v1424_x_1 = c_l_lean_parser_attr_grinddef_closed_2();
        let v1424_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1426_x_2 = f_l_lean_name_mkstr2(v1424_x_2.clone(), v1424_x_1.clone());
        let v1426_x_3 = c_l_lean_parser_attr_grinddef_closed_2();
        let v1420_x_2 = ctor(9, [v1426_x_3.clone(), v1426_x_2.clone(), v1426_x_1.clone()], 0).finish();
        let v1420_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let v1421_x_1 = ctor(2, [v1420_x_3.clone(), v1420_x_2.clone(), v1420_x_1.clone()], 0).finish();
        let v1421_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let v1422_x_2 = ctor(1, [v1421_x_2.clone(), v1421_x_1.clone()], 0).finish();
        let v1422_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1423_x_1 = ctor(2, [v1422_x_3.clone(), v1422_x_2.clone(), v1422_x_1.clone()], 0).finish();
        let v1419_x_1 = c_l_lean_parser_attr_grinddef_closed_0();
        let v1419_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1419_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1419_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1423_x_2 = f_l_lean_name_mkstr4(v1419_x_4.clone(), v1419_x_3.clone(), v1419_x_2.clone(), v1419_x_1.clone());
        let v1423_x_3 = c_l_lean_parser_attr_grinddef_closed_0();
        ctor(9, [v1423_x_3.clone(), v1423_x_2.clone(), v1423_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_0 "Lean.Parser.Attr.grindDef._closed_0" = { s("grindDef") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_2 "Lean.Parser.Attr.grindDef._closed_2" = { s(".") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_6 "Lean.Parser.Attr.grindDef._closed_6" = { s("·") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindEq", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindeq "Lean.Parser.Attr.grindEq" = {
        let v1433_x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let v1433_x_2 = c_l_lean_parser_attr_grindeq_closed_3();
        let v1433_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1434_x_1 = ctor(2, [v1433_x_3.clone(), v1433_x_2.clone(), v1433_x_1.clone()], 0).finish();
        let v1430_x_1 = c_l_lean_parser_attr_grindeq_closed_0();
        let v1430_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1430_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1430_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1434_x_2 = f_l_lean_name_mkstr4(v1430_x_4.clone(), v1430_x_3.clone(), v1430_x_2.clone(), v1430_x_1.clone());
        let v1434_x_3 = c_l_lean_parser_attr_grindeq_closed_0();
        ctor(9, [v1434_x_3.clone(), v1434_x_2.clone(), v1434_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_0 "Lean.Parser.Attr.grindEq._closed_0" = { s("grindEq") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_3 "Lean.Parser.Attr.grindEq._closed_3" = { let x_1 = s("="); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_5 "Lean.Parser.Attr.grindEq._closed_5" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_6 "Lean.Parser.Attr.grindEq._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindgen();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindEqBoth", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindeqboth "Lean.Parser.Attr.grindEqBoth" = {
        let v1439_x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let v1437_x_1 = c_l_lean_parser_attr_grindeqrhs_closed_5();
        let v1436_x_1 = c_l_lean_parser_attr_grindeq_closed_3();
        let v1436_x_2 = c_l_lean_parser_attr_grindeqrhs_closed_5();
        let v1436_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1437_x_2 = ctor(2, [v1436_x_3.clone(), v1436_x_2.clone(), v1436_x_1.clone()], 0).finish();
        let v1437_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1438_x_1 = ctor(2, [v1437_x_3.clone(), v1437_x_2.clone(), v1437_x_1.clone()], 0).finish();
        let v1438_x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let v1439_x_2 = ctor(1, [v1438_x_2.clone(), v1438_x_1.clone()], 0).finish();
        let v1439_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1440_x_1 = ctor(2, [v1439_x_3.clone(), v1439_x_2.clone(), v1439_x_1.clone()], 0).finish();
        let v1435_x_1 = c_l_lean_parser_attr_grindeqboth_closed_0();
        let v1435_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1435_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1435_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1440_x_2 = f_l_lean_name_mkstr4(v1435_x_4.clone(), v1435_x_3.clone(), v1435_x_2.clone(), v1435_x_1.clone());
        let v1440_x_3 = c_l_lean_parser_attr_grindeqboth_closed_0();
        ctor(9, [v1440_x_3.clone(), v1440_x_2.clone(), v1440_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqboth_closed_0 "Lean.Parser.Attr.grindEqBoth._closed_0" = { s("grindEqBoth") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindEqBwd", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindeqbwd "Lean.Parser.Attr.grindEqBwd" = {
        let v1445_x_1 = c_l_lean_parser_attr_grindeq_closed_3();
        let v1445_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_14();
        let v1445_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1446_x_1 = ctor(2, [v1445_x_3.clone(), v1445_x_2.clone(), v1445_x_1.clone()], 0).finish();
        let v1446_x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let v1447_x_1 = ctor(1, [v1446_x_2.clone(), v1446_x_1.clone()], 0).finish();
        let v1447_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_7();
        let v1448_x_1 = ctor(1, [v1447_x_2.clone(), v1447_x_1.clone()], 0).finish();
        let v1442_x_1 = c_l_lean_parser_attr_grindeq_closed_3();
        let v1442_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_9();
        let v1442_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1443_x_1 = ctor(2, [v1442_x_3.clone(), v1442_x_2.clone(), v1442_x_1.clone()], 0).finish();
        let v1443_x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let v1444_x_1 = ctor(1, [v1443_x_2.clone(), v1443_x_1.clone()], 0).finish();
        let v1444_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_7();
        let v1448_x_2 = ctor(1, [v1444_x_2.clone(), v1444_x_1.clone()], 0).finish();
        let v1448_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let v1449_x_1 = ctor(2, [v1448_x_3.clone(), v1448_x_2.clone(), v1448_x_1.clone()], 0).finish();
        let v1449_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let v1451_x_1 = ctor(1, [v1449_x_2.clone(), v1449_x_1.clone()], 0).finish();
        let v1441_x_1 = c_l_lean_parser_attr_grindeqbwd_closed_0();
        let v1441_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1441_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1441_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1451_x_2 = f_l_lean_name_mkstr4(v1441_x_4.clone(), v1441_x_3.clone(), v1441_x_2.clone(), v1441_x_1.clone());
        let v1451_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_0();
        ctor(9, [v1451_x_3.clone(), v1451_x_2.clone(), v1451_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_0 "Lean.Parser.Attr.grindEqBwd._closed_0" = { s("grindEqBwd") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_13 "Lean.Parser.Attr.grindEqBwd._closed_13" = { s("<-") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_14 "Lean.Parser.Attr.grindEqBwd._closed_14" = { let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_13(); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_3 "Lean.Parser.Attr.grindEqBwd._closed_3" = { let x_1 = s("patternIgnore"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_5 "Lean.Parser.Attr.grindEqBwd._closed_5" = { let x_1 = s("orelse"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_7 "Lean.Parser.Attr.grindEqBwd._closed_7" = { let x_1 = s("group"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_8 "Lean.Parser.Attr.grindEqBwd._closed_8" = { s("←") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_9 "Lean.Parser.Attr.grindEqBwd._closed_9" = { let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_8(); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindEqRhs", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindeqrhs "Lean.Parser.Attr.grindEqRhs" = {
        let v1459_x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let v1457_x_1 = c_l_lean_parser_attr_grindeqrhs_closed_5();
        let v1457_x_2 = c_l_lean_parser_attr_grindeq_closed_3();
        let v1457_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1458_x_1 = ctor(2, [v1457_x_3.clone(), v1457_x_2.clone(), v1457_x_1.clone()], 0).finish();
        let v1458_x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let v1459_x_2 = ctor(1, [v1458_x_2.clone(), v1458_x_1.clone()], 0).finish();
        let v1459_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1460_x_1 = ctor(2, [v1459_x_3.clone(), v1459_x_2.clone(), v1459_x_1.clone()], 0).finish();
        let v1454_x_1 = c_l_lean_parser_attr_grindeqrhs_closed_0();
        let v1454_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1454_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1454_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1460_x_2 = f_l_lean_name_mkstr4(v1454_x_4.clone(), v1454_x_3.clone(), v1454_x_2.clone(), v1454_x_1.clone());
        let v1460_x_3 = c_l_lean_parser_attr_grindeqrhs_closed_0();
        ctor(9, [v1460_x_3.clone(), v1460_x_2.clone(), v1460_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_0 "Lean.Parser.Attr.grindEqRhs._closed_0" = { s("grindEqRhs") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_3 "Lean.Parser.Attr.grindEqRhs._closed_3" = { let x_1 = s("atomic"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_5 "Lean.Parser.Attr.grindEqRhs._closed_5" = { let x_1 = s("_"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindExt", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindext "Lean.Parser.Attr.grindExt" = {
        let v1463_x_1 = 0u8;
        let v1463_x_2 = s("ext");
        let v1464_x_1 = ctor(6, [v1463_x_2.clone()], 1).u8(0, v1463_x_1).finish();
        let v1461_x_1 = c_l_lean_parser_attr_grindext_closed_0();
        let v1461_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1461_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1461_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1464_x_2 = f_l_lean_name_mkstr4(v1461_x_4.clone(), v1461_x_3.clone(), v1461_x_2.clone(), v1461_x_1.clone());
        let v1464_x_3 = c_l_lean_parser_attr_grindext_closed_0();
        ctor(9, [v1464_x_3.clone(), v1464_x_2.clone(), v1464_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindext_closed_0 "Lean.Parser.Attr.grindExt._closed_0" = { s("grindExt") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindFunCC", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindfuncc "Lean.Parser.Attr.grindFunCC" = {
        let v1467_x_1 = 0u8;
        let v1467_x_2 = s("funCC");
        let v1468_x_1 = ctor(6, [v1467_x_2.clone()], 1).u8(0, v1467_x_1).finish();
        let v1465_x_1 = c_l_lean_parser_attr_grindfuncc_closed_0();
        let v1465_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1465_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1465_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1468_x_2 = f_l_lean_name_mkstr4(v1465_x_4.clone(), v1465_x_3.clone(), v1465_x_2.clone(), v1465_x_1.clone());
        let v1468_x_3 = c_l_lean_parser_attr_grindfuncc_closed_0();
        ctor(9, [v1468_x_3.clone(), v1468_x_2.clone(), v1468_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfuncc_closed_0 "Lean.Parser.Attr.grindFunCC._closed_0" = { s("grindFunCC") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindFwd", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindfwd "Lean.Parser.Attr.grindFwd" = {
        let v1477_x_1 = c_l_lean_parser_attr_grindfwd_closed_6();
        let v1478_x_1 = ctor(5, [v1477_x_1.clone()], 0).finish();
        let v1476_x_1 = c_l_lean_parser_attr_grindfwd_closed_6();
        let v1476_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1478_x_2 = f_l_lean_name_mkstr2(v1476_x_2.clone(), v1476_x_1.clone());
        let v1478_x_3 = c_l_lean_parser_attr_grindfwd_closed_6();
        let v1470_x_1 = ctor(9, [v1478_x_3.clone(), v1478_x_2.clone(), v1478_x_1.clone()], 0).finish();
        let v1474_x_1 = c_l_lean_parser_attr_grindfwd_closed_2();
        let v1475_x_1 = ctor(5, [v1474_x_1.clone()], 0).finish();
        let v1473_x_1 = c_l_lean_parser_attr_grindfwd_closed_2();
        let v1473_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1475_x_2 = f_l_lean_name_mkstr2(v1473_x_2.clone(), v1473_x_1.clone());
        let v1475_x_3 = c_l_lean_parser_attr_grindfwd_closed_2();
        let v1470_x_2 = ctor(9, [v1475_x_3.clone(), v1475_x_2.clone(), v1475_x_1.clone()], 0).finish();
        let v1470_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let v1471_x_1 = ctor(2, [v1470_x_3.clone(), v1470_x_2.clone(), v1470_x_1.clone()], 0).finish();
        let v1471_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let v1472_x_1 = ctor(1, [v1471_x_2.clone(), v1471_x_1.clone()], 0).finish();
        let v1469_x_1 = c_l_lean_parser_attr_grindfwd_closed_0();
        let v1469_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1469_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1469_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1472_x_2 = f_l_lean_name_mkstr4(v1469_x_4.clone(), v1469_x_3.clone(), v1469_x_2.clone(), v1469_x_1.clone());
        let v1472_x_3 = c_l_lean_parser_attr_grindfwd_closed_0();
        ctor(9, [v1472_x_3.clone(), v1472_x_2.clone(), v1472_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_0 "Lean.Parser.Attr.grindFwd._closed_0" = { s("grindFwd") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_2 "Lean.Parser.Attr.grindFwd._closed_2" = { s("→") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_6 "Lean.Parser.Attr.grindFwd._closed_6" = { s("->") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindGen", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindgen "Lean.Parser.Attr.grindGen" = {
        let v1486_x_1 = 0u8;
        let v1486_x_2 = s("gen");
        let v1479_x_1 = ctor(6, [v1486_x_2.clone()], 1).u8(0, v1486_x_1).finish();
        let v1479_x_2 = c_l_lean_parser_attr_grindgen_closed_7();
        let v1479_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1480_x_1 = ctor(2, [v1479_x_3.clone(), v1479_x_2.clone(), v1479_x_1.clone()], 0).finish();
        let v1481_x_1 = c_l_lean_parser_attr_grindgen_closed_0();
        let v1481_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1481_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1481_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1480_x_2 = f_l_lean_name_mkstr4(v1481_x_4.clone(), v1481_x_3.clone(), v1481_x_2.clone(), v1481_x_1.clone());
        let v1480_x_3 = c_l_lean_parser_attr_grindgen_closed_0();
        ctor(9, [v1480_x_3.clone(), v1480_x_2.clone(), v1480_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_0 "Lean.Parser.Attr.grindGen._closed_0" = { s("grindGen") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_1 "Lean.Parser.Attr.grindGen._closed_1" = { s("Attr") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_4 "Lean.Parser.Attr.grindGen._closed_4" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_7 "Lean.Parser.Attr.grindGen._closed_7" = {
        let v1484_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v1484_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindHom", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindhom "Lean.Parser.Attr.grindHom" = {
        let v1489_x_1 = c_l_lean_parser_attr_grindhom_closed_3();
        let v1487_x_1 = c_l_lean_parser_attr_grindhom_closed_0();
        let v1487_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1487_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1487_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1489_x_2 = f_l_lean_name_mkstr4(v1487_x_4.clone(), v1487_x_3.clone(), v1487_x_2.clone(), v1487_x_1.clone());
        let v1489_x_3 = c_l_lean_parser_attr_grindhom_closed_0();
        ctor(9, [v1489_x_3.clone(), v1489_x_2.clone(), v1489_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhom_closed_0 "Lean.Parser.Attr.grindHom._closed_0" = { s("grindHom") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhom_closed_3 "Lean.Parser.Attr.grindHom._closed_3" = { let x_1 = 0u8; let x_2 = s("hom"); ctor(6, [x_2.clone()], 1).u8(0, x_1).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindHomFallback", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindhomfallback "Lean.Parser.Attr.grindHomFallback" = {
        let v1493_x_1 = 0u8;
        let v1493_x_2 = s("fallback");
        let v1494_x_1 = ctor(6, [v1493_x_2.clone()], 1).u8(0, v1493_x_1).finish();
        let v1491_x_1 = c_l_lean_parser_attr_grindgen_closed_7();
        let v1491_x_2 = c_l_lean_parser_attr_grindhom_closed_3();
        let v1491_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1494_x_2 = ctor(2, [v1491_x_3.clone(), v1491_x_2.clone(), v1491_x_1.clone()], 0).finish();
        let v1494_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1495_x_1 = ctor(2, [v1494_x_3.clone(), v1494_x_2.clone(), v1494_x_1.clone()], 0).finish();
        let v1490_x_1 = c_l_lean_parser_attr_grindhomfallback_closed_0();
        let v1490_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1490_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1490_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1495_x_2 = f_l_lean_name_mkstr4(v1490_x_4.clone(), v1490_x_3.clone(), v1490_x_2.clone(), v1490_x_1.clone());
        let v1495_x_3 = c_l_lean_parser_attr_grindhomfallback_closed_0();
        ctor(9, [v1495_x_3.clone(), v1495_x_2.clone(), v1495_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhomfallback_closed_0 "Lean.Parser.Attr.grindHomFallback._closed_0" = { s("grindHomFallback") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindHomPred", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindhompred "Lean.Parser.Attr.grindHomPred" = {
        let v1498_x_1 = 0u8;
        let v1498_x_2 = s("hom_pred");
        let v1499_x_1 = ctor(6, [v1498_x_2.clone()], 1).u8(0, v1498_x_1).finish();
        let v1496_x_1 = c_l_lean_parser_attr_grindhompred_closed_0();
        let v1496_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1496_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1496_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1499_x_2 = f_l_lean_name_mkstr4(v1496_x_4.clone(), v1496_x_3.clone(), v1496_x_2.clone(), v1496_x_1.clone());
        let v1499_x_3 = c_l_lean_parser_attr_grindhompred_closed_0();
        ctor(9, [v1499_x_3.clone(), v1499_x_2.clone(), v1499_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhompred_closed_0 "Lean.Parser.Attr.grindHomPred._closed_0" = { s("grindHomPred") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindInj", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindinj "Lean.Parser.Attr.grindInj" = {
        let v1502_x_1 = 0u8;
        let v1502_x_2 = s("inj");
        let v1503_x_1 = ctor(6, [v1502_x_2.clone()], 1).u8(0, v1502_x_1).finish();
        let v1500_x_1 = c_l_lean_parser_attr_grindinj_closed_0();
        let v1500_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1500_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1500_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1503_x_2 = f_l_lean_name_mkstr4(v1500_x_4.clone(), v1500_x_3.clone(), v1500_x_2.clone(), v1500_x_1.clone());
        let v1503_x_3 = c_l_lean_parser_attr_grindinj_closed_0();
        ctor(9, [v1503_x_3.clone(), v1503_x_2.clone(), v1503_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindinj_closed_0 "Lean.Parser.Attr.grindInj._closed_0" = { s("grindInj") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindIntro", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindintro "Lean.Parser.Attr.grindIntro" = {
        let v1506_x_1 = 0u8;
        let v1506_x_2 = s("intro");
        let v1507_x_1 = ctor(6, [v1506_x_2.clone()], 1).u8(0, v1506_x_1).finish();
        let v1504_x_1 = c_l_lean_parser_attr_grindintro_closed_0();
        let v1504_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1504_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1504_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1507_x_2 = f_l_lean_name_mkstr4(v1504_x_4.clone(), v1504_x_3.clone(), v1504_x_2.clone(), v1504_x_1.clone());
        let v1507_x_3 = c_l_lean_parser_attr_grindintro_closed_0();
        ctor(9, [v1507_x_3.clone(), v1507_x_2.clone(), v1507_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindintro_closed_0 "Lean.Parser.Attr.grindIntro._closed_0" = { s("grindIntro") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindLR", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindlr "Lean.Parser.Attr.grindLR" = {
        let v1516_x_1 = c_l_lean_parser_attr_grindlr_closed_6();
        let v1517_x_1 = ctor(5, [v1516_x_1.clone()], 0).finish();
        let v1515_x_1 = c_l_lean_parser_attr_grindlr_closed_6();
        let v1515_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1517_x_2 = f_l_lean_name_mkstr2(v1515_x_2.clone(), v1515_x_1.clone());
        let v1517_x_3 = c_l_lean_parser_attr_grindlr_closed_6();
        let v1509_x_1 = ctor(9, [v1517_x_3.clone(), v1517_x_2.clone(), v1517_x_1.clone()], 0).finish();
        let v1513_x_1 = c_l_lean_parser_attr_grindlr_closed_2();
        let v1514_x_1 = ctor(5, [v1513_x_1.clone()], 0).finish();
        let v1512_x_1 = c_l_lean_parser_attr_grindlr_closed_2();
        let v1512_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1514_x_2 = f_l_lean_name_mkstr2(v1512_x_2.clone(), v1512_x_1.clone());
        let v1514_x_3 = c_l_lean_parser_attr_grindlr_closed_2();
        let v1509_x_2 = ctor(9, [v1514_x_3.clone(), v1514_x_2.clone(), v1514_x_1.clone()], 0).finish();
        let v1509_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let v1510_x_1 = ctor(2, [v1509_x_3.clone(), v1509_x_2.clone(), v1509_x_1.clone()], 0).finish();
        let v1510_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let v1511_x_1 = ctor(1, [v1510_x_2.clone(), v1510_x_1.clone()], 0).finish();
        let v1508_x_1 = c_l_lean_parser_attr_grindlr_closed_0();
        let v1508_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1508_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1508_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1511_x_2 = f_l_lean_name_mkstr4(v1508_x_4.clone(), v1508_x_3.clone(), v1508_x_2.clone(), v1508_x_1.clone());
        let v1511_x_3 = c_l_lean_parser_attr_grindlr_closed_0();
        ctor(9, [v1511_x_3.clone(), v1511_x_2.clone(), v1511_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_0 "Lean.Parser.Attr.grindLR._closed_0" = { s("grindLR") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_2 "Lean.Parser.Attr.grindLR._closed_2" = { s("⇒") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_6 "Lean.Parser.Attr.grindLR._closed_6" = { s("=>") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindMod", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindmod "Lean.Parser.Attr.grindMod" = {
        let v1519_x_1 = c_l_lean_parser_attr_grind_mod_quot_closed_8();
        let v1518_x_1 = c_l_lean_parser_attr_grindmod_closed_0();
        let v1518_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1518_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1518_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1519_x_2 = f_l_lean_name_mkstr4(v1518_x_4.clone(), v1518_x_3.clone(), v1518_x_2.clone(), v1518_x_1.clone());
        let v1519_x_3 = c_l_lean_parser_attr_grindmod_closed_0();
        ctor(9, [v1519_x_3.clone(), v1519_x_2.clone(), v1519_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_0 "Lean.Parser.Attr.grindMod._closed_0" = { s("grindMod") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindNorm", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindnorm "Lean.Parser.Attr.grindNorm" = {
        let v1523_x_1 = c_l_lean_parser_attr_grindnorm_closed_11();
        let v1524_x_1 = ctor(5, [v1523_x_1.clone()], 0).finish();
        let v1522_x_1 = c_l_lean_parser_attr_grindnorm_closed_11();
        let v1522_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1524_x_2 = f_l_lean_name_mkstr2(v1522_x_2.clone(), v1522_x_1.clone());
        let v1524_x_3 = c_l_lean_parser_attr_grindnorm_closed_11();
        let v1525_x_1 = ctor(9, [v1524_x_3.clone(), v1524_x_2.clone(), v1524_x_1.clone()], 0).finish();
        let v1536_x_1 = c_l_lean_parser_attr_grindnorm_closed_7();
        let v1521_x_1 = ctor(5, [v1536_x_1.clone()], 0).finish();
        let v1535_x_1 = c_l_lean_parser_attr_grindnorm_closed_7();
        let v1535_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1521_x_2 = f_l_lean_name_mkstr2(v1535_x_2.clone(), v1535_x_1.clone());
        let v1521_x_3 = c_l_lean_parser_attr_grindnorm_closed_7();
        let v1525_x_2 = ctor(9, [v1521_x_3.clone(), v1521_x_2.clone(), v1521_x_1.clone()], 0).finish();
        let v1525_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let v1526_x_1 = ctor(2, [v1525_x_3.clone(), v1525_x_2.clone(), v1525_x_1.clone()], 0).finish();
        let v1526_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let v1527_x_1 = ctor(1, [v1526_x_2.clone(), v1526_x_1.clone()], 0).finish();
        let v1527_x_2 = c_l_lean_parser_attr_grindeq_closed_5();
        let v1528_x_1 = ctor(1, [v1527_x_2.clone(), v1527_x_1.clone()], 0).finish();
        let v1532_x_1 = G_L_LEAN_PARSER_TACTIC_SIMPPOST.get().clone();
        let v1532_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPPRE.get().clone();
        let v1532_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let v1533_x_1 = ctor(2, [v1532_x_3.clone(), v1532_x_2.clone(), v1532_x_1.clone()], 0).finish();
        let v1533_x_2 = c_l_lean_parser_attr_grindeq_closed_5();
        let v1534_x_1 = ctor(1, [v1533_x_2.clone(), v1533_x_1.clone()], 0).finish();
        let v1531_x_1 = 0u8;
        let v1531_x_2 = s("norm");
        let v1534_x_2 = ctor(6, [v1531_x_2.clone()], 1).u8(0, v1531_x_1).finish();
        let v1534_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1528_x_2 = ctor(2, [v1534_x_3.clone(), v1534_x_2.clone(), v1534_x_1.clone()], 0).finish();
        let v1528_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1529_x_1 = ctor(2, [v1528_x_3.clone(), v1528_x_2.clone(), v1528_x_1.clone()], 0).finish();
        let v1520_x_1 = c_l_lean_parser_attr_grindnorm_closed_0();
        let v1520_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1520_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1520_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1529_x_2 = f_l_lean_name_mkstr4(v1520_x_4.clone(), v1520_x_3.clone(), v1520_x_2.clone(), v1520_x_1.clone());
        let v1529_x_3 = c_l_lean_parser_attr_grindnorm_closed_0();
        ctor(9, [v1529_x_3.clone(), v1529_x_2.clone(), v1529_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_0 "Lean.Parser.Attr.grindNorm._closed_0" = { s("grindNorm") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_11 "Lean.Parser.Attr.grindNorm._closed_11" = { s(" <-") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_7 "Lean.Parser.Attr.grindNorm._closed_7" = { s(" ←") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindRL", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindrl "Lean.Parser.Attr.grindRL" = {
        let v1545_x_1 = c_l_lean_parser_attr_grindrl_closed_6();
        let v1546_x_1 = ctor(5, [v1545_x_1.clone()], 0).finish();
        let v1544_x_1 = c_l_lean_parser_attr_grindrl_closed_6();
        let v1544_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1546_x_2 = f_l_lean_name_mkstr2(v1544_x_2.clone(), v1544_x_1.clone());
        let v1546_x_3 = c_l_lean_parser_attr_grindrl_closed_6();
        let v1538_x_1 = ctor(9, [v1546_x_3.clone(), v1546_x_2.clone(), v1546_x_1.clone()], 0).finish();
        let v1542_x_1 = c_l_lean_parser_attr_grindrl_closed_2();
        let v1543_x_1 = ctor(5, [v1542_x_1.clone()], 0).finish();
        let v1541_x_1 = c_l_lean_parser_attr_grindrl_closed_2();
        let v1541_x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let v1543_x_2 = f_l_lean_name_mkstr2(v1541_x_2.clone(), v1541_x_1.clone());
        let v1543_x_3 = c_l_lean_parser_attr_grindrl_closed_2();
        let v1538_x_2 = ctor(9, [v1543_x_3.clone(), v1543_x_2.clone(), v1543_x_1.clone()], 0).finish();
        let v1538_x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let v1539_x_1 = ctor(2, [v1538_x_3.clone(), v1538_x_2.clone(), v1538_x_1.clone()], 0).finish();
        let v1539_x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let v1540_x_1 = ctor(1, [v1539_x_2.clone(), v1539_x_1.clone()], 0).finish();
        let v1537_x_1 = c_l_lean_parser_attr_grindrl_closed_0();
        let v1537_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1537_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1537_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1540_x_2 = f_l_lean_name_mkstr4(v1537_x_4.clone(), v1537_x_3.clone(), v1537_x_2.clone(), v1537_x_1.clone());
        let v1540_x_3 = c_l_lean_parser_attr_grindrl_closed_0();
        ctor(9, [v1540_x_3.clone(), v1540_x_2.clone(), v1540_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_0 "Lean.Parser.Attr.grindRL._closed_0" = { s("grindRL") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_2 "Lean.Parser.Attr.grindRL._closed_2" = { s("⇐") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_6 "Lean.Parser.Attr.grindRL._closed_6" = { s("<=") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindSym", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindsym "Lean.Parser.Attr.grindSym" = {
        let v1553_x_1 = nat(0);
        let v1552_x_1 = s("prio");
        let v1553_x_2 = f_l_lean_name_mkstr1(v1552_x_1.clone());
        let v1554_x_1 = ctor(7, [v1553_x_2.clone(), v1553_x_1.clone()], 0).finish();
        let v1550_x_1 = c_l_lean_parser_attr_grindgen_closed_7();
        let v1549_x_1 = 0u8;
        let v1549_x_2 = s("symbol");
        let v1550_x_2 = ctor(6, [v1549_x_2.clone()], 1).u8(0, v1549_x_1).finish();
        let v1550_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1554_x_2 = ctor(2, [v1550_x_3.clone(), v1550_x_2.clone(), v1550_x_1.clone()], 0).finish();
        let v1554_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1555_x_1 = ctor(2, [v1554_x_3.clone(), v1554_x_2.clone(), v1554_x_1.clone()], 0).finish();
        let v1547_x_1 = c_l_lean_parser_attr_grindsym_closed_0();
        let v1547_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1547_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1547_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1555_x_2 = f_l_lean_name_mkstr4(v1547_x_4.clone(), v1547_x_3.clone(), v1547_x_2.clone(), v1547_x_1.clone());
        let v1555_x_3 = c_l_lean_parser_attr_grindsym_closed_0();
        ctor(9, [v1555_x_3.clone(), v1555_x_2.clone(), v1555_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_0 "Lean.Parser.Attr.grindSym._closed_0" = { s("grindSym") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindUnfold", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindunfold "Lean.Parser.Attr.grindUnfold" = {
        let v1558_x_1 = 0u8;
        let v1558_x_2 = s("unfold");
        let v1559_x_1 = ctor(6, [v1558_x_2.clone()], 1).u8(0, v1558_x_1).finish();
        let v1556_x_1 = c_l_lean_parser_attr_grindunfold_closed_0();
        let v1556_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1556_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1556_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1559_x_2 = f_l_lean_name_mkstr4(v1556_x_4.clone(), v1556_x_3.clone(), v1556_x_2.clone(), v1556_x_1.clone());
        let v1559_x_3 = c_l_lean_parser_attr_grindunfold_closed_0();
        ctor(9, [v1559_x_3.clone(), v1559_x_2.clone(), v1559_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindunfold_closed_0 "Lean.Parser.Attr.grindUnfold._closed_0" = { s("grindUnfold") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindUsr", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindusr "Lean.Parser.Attr.grindUsr" = {
        let v1562_x_1 = 0u8;
        let v1562_x_2 = s("usr");
        let v1563_x_1 = ctor(6, [v1562_x_2.clone()], 1).u8(0, v1562_x_1).finish();
        let v1560_x_1 = c_l_lean_parser_attr_grindusr_closed_0();
        let v1560_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1560_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1560_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1563_x_2 = f_l_lean_name_mkstr4(v1560_x_4.clone(), v1560_x_3.clone(), v1560_x_2.clone(), v1560_x_1.clone());
        let v1563_x_3 = c_l_lean_parser_attr_grindusr_closed_0();
        ctor(9, [v1563_x_3.clone(), v1563_x_2.clone(), v1563_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindusr_closed_0 "Lean.Parser.Attr.grindUsr._closed_0" = { s("grindUsr") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.lia", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_lia "Lean.Parser.Attr.lia" = {
        let v1566_x_1 = c_l_lean_parser_attr_grind_closed_4();
        let v1565_x_1 = 0u8;
        let v1565_x_2 = c_l_lean_parser_attr_lia_closed_0();
        let v1566_x_2 = ctor(6, [v1565_x_2.clone()], 1).u8(0, v1565_x_1).finish();
        let v1566_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1567_x_1 = ctor(2, [v1566_x_3.clone(), v1566_x_2.clone(), v1566_x_1.clone()], 0).finish();
        let v1567_x_2 = nat(1022);
        let v1564_x_1 = c_l_lean_parser_attr_lia_closed_0();
        let v1564_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1564_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1564_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1567_x_3 = f_l_lean_name_mkstr4(v1564_x_4.clone(), v1564_x_3.clone(), v1564_x_2.clone(), v1564_x_1.clone());
        ctor(3, [v1567_x_3.clone(), v1567_x_2.clone(), v1567_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_closed_0 "Lean.Parser.Attr.lia._closed_0" = { s("lia") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.lia!", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_lia_x21 "Lean.Parser.Attr.lia!" = {
        let v1570_x_1 = c_l_lean_parser_attr_grind_closed_4();
        let v1569_x_1 = 0u8;
        let v1569_x_2 = c_l_lean_parser_attr_lia_x21_closed_0();
        let v1570_x_2 = ctor(6, [v1569_x_2.clone()], 1).u8(0, v1569_x_1).finish();
        let v1570_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1571_x_1 = ctor(2, [v1570_x_3.clone(), v1570_x_2.clone(), v1570_x_1.clone()], 0).finish();
        let v1571_x_2 = nat(1022);
        let v1568_x_1 = c_l_lean_parser_attr_lia_x21_closed_0();
        let v1568_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1568_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1568_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1571_x_3 = f_l_lean_name_mkstr4(v1568_x_4.clone(), v1568_x_3.clone(), v1568_x_2.clone(), v1568_x_1.clone());
        ctor(3, [v1571_x_3.clone(), v1571_x_2.clone(), v1571_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_closed_0 "Lean.Parser.Attr.lia!._closed_0" = { s("lia!") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.lia!?", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_lia_x21_x3f "Lean.Parser.Attr.lia!?" = {
        let v1574_x_1 = c_l_lean_parser_attr_grind_closed_4();
        let v1573_x_1 = 0u8;
        let v1573_x_2 = c_l_lean_parser_attr_lia_x21_x3f_closed_0();
        let v1574_x_2 = ctor(6, [v1573_x_2.clone()], 1).u8(0, v1573_x_1).finish();
        let v1574_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1575_x_1 = ctor(2, [v1574_x_3.clone(), v1574_x_2.clone(), v1574_x_1.clone()], 0).finish();
        let v1575_x_2 = nat(1022);
        let v1572_x_1 = c_l_lean_parser_attr_lia_x21_x3f_closed_0();
        let v1572_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1572_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1572_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1575_x_3 = f_l_lean_name_mkstr4(v1572_x_4.clone(), v1572_x_3.clone(), v1572_x_2.clone(), v1572_x_1.clone());
        ctor(3, [v1575_x_3.clone(), v1575_x_2.clone(), v1575_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_x3f_closed_0 "Lean.Parser.Attr.lia!?._closed_0" = { s("lia!?") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.lia?", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_lia_x3f "Lean.Parser.Attr.lia?" = {
        let v1578_x_1 = c_l_lean_parser_attr_grind_closed_4();
        let v1577_x_1 = 0u8;
        let v1577_x_2 = c_l_lean_parser_attr_lia_x3f_closed_0();
        let v1578_x_2 = ctor(6, [v1577_x_2.clone()], 1).u8(0, v1577_x_1).finish();
        let v1578_x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let v1579_x_1 = ctor(2, [v1578_x_3.clone(), v1578_x_2.clone(), v1578_x_1.clone()], 0).finish();
        let v1579_x_2 = nat(1022);
        let v1576_x_1 = c_l_lean_parser_attr_lia_x3f_closed_0();
        let v1576_x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let v1576_x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1576_x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1579_x_3 = f_l_lean_name_mkstr4(v1576_x_4.clone(), v1576_x_3.clone(), v1576_x_2.clone(), v1576_x_1.clone());
        ctor(3, [v1579_x_3.clone(), v1579_x_2.clone(), v1579_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x3f_closed_0 "Lean.Parser.Attr.lia?._closed_0" = { s("lia?") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.grind_mod", module = "Init.Grind.Attr")] pub c_l_lean_parser_category_grind_mod "Lean.Parser.Category.grind_mod" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.resetGrindAttrs", module = "Init.Grind.Attr")] pub c_l_lean_parser_resetgrindattrs "Lean.Parser.resetGrindAttrs" = {
        let v1917_x_1 = s("reset_grind_attrs%");
        let v1918_x_1 = ctor(5, [v1917_x_1.clone()], 0).finish();
        let v1918_x_2 = nat(1024);
        let v1915_x_1 = s("resetGrindAttrs");
        let v1915_x_2 = c_l_lean_parser_resetgrindattrs_closed_1();
        let v1915_x_3 = c_l_lean_parser_resetgrindattrs_closed_0();
        let v1918_x_3 = f_l_lean_name_mkstr3(v1915_x_3.clone(), v1915_x_2.clone(), v1915_x_1.clone());
        ctor(3, [v1918_x_3.clone(), v1918_x_2.clone(), v1918_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_0 "Lean.Parser.resetGrindAttrs._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_1 "Lean.Parser.resetGrindAttrs._closed_1" = { s("Parser") } }
}
