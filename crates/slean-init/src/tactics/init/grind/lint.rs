//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_TACTIC_CONFIGITEM: lean_obj::Obj = "l_Lean_Parser_Tactic_configItem";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.grindLintCheck", module = "Init.Grind.Lint")] pub c_l_lean_grind_grindlintcheck "Lean.Grind.grindLintCheck" = {
        let v1069_x_1 = c_l_lean_grind_grindlintcheck_closed_35();
        let v1059_x_1 = 0u8;
        let v1059_x_2 = s("module");
        let v1060_x_1 = ctor(6, [v1059_x_2.clone()], 1).u8(0, v1059_x_1).finish();
        let v1060_x_2 = c_l_lean_grind_grindlintcheck_closed_10();
        let v1060_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1061_x_1 = ctor(2, [v1060_x_3.clone(), v1060_x_2.clone(), v1060_x_1.clone()], 0).finish();
        let v1061_x_2 = c_l_lean_grind_grindlintcheck_closed_21();
        let v1062_x_1 = ctor(1, [v1061_x_2.clone(), v1061_x_1.clone()], 0).finish();
        let v1056_x_1 = s("in");
        let v1057_x_1 = ctor(5, [v1056_x_1.clone()], 0).finish();
        let v1057_x_2 = c_l_lean_grind_grindlintcheck_closed_10();
        let v1057_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1062_x_2 = ctor(2, [v1057_x_3.clone(), v1057_x_2.clone(), v1057_x_1.clone()], 0).finish();
        let v1062_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1069_x_2 = ctor(2, [v1062_x_3.clone(), v1062_x_2.clone(), v1062_x_1.clone()], 0).finish();
        let v1069_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1070_x_1 = ctor(2, [v1069_x_3.clone(), v1069_x_2.clone(), v1069_x_1.clone()], 0).finish();
        let v1070_x_2 = c_l_lean_grind_grindlintcheck_closed_21();
        let v1071_x_1 = ctor(1, [v1070_x_2.clone(), v1070_x_1.clone()], 0).finish();
        let v1052_x_1 = c_l_lean_grind_grindlintcheck_closed_18();
        let v1047_x_1 = 0u8;
        let v1047_x_2 = s("check");
        let v1048_x_1 = ctor(6, [v1047_x_2.clone()], 1).u8(0, v1047_x_1).finish();
        let v1048_x_2 = c_l_lean_grind_grindlintcheck_closed_11();
        let v1048_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1052_x_2 = ctor(2, [v1048_x_3.clone(), v1048_x_2.clone(), v1048_x_1.clone()], 0).finish();
        let v1052_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1071_x_2 = ctor(2, [v1052_x_3.clone(), v1052_x_2.clone(), v1052_x_1.clone()], 0).finish();
        let v1071_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1072_x_1 = ctor(2, [v1071_x_3.clone(), v1071_x_2.clone(), v1071_x_1.clone()], 0).finish();
        let v1072_x_2 = nat(1022);
        let v1063_x_1 = s("grindLintCheck");
        let v1063_x_2 = c_l_lean_grind_grindlintcheck_closed_1();
        let v1063_x_3 = c_l_lean_grind_grindlintcheck_closed_0();
        let v1072_x_3 = f_l_lean_name_mkstr3(v1063_x_3.clone(), v1063_x_2.clone(), v1063_x_1.clone());
        ctor(3, [v1072_x_3.clone(), v1072_x_2.clone(), v1072_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_grindlintcheck_closed_0 "Lean.Grind.grindLintCheck._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_grindlintcheck_closed_1 "Lean.Grind.grindLintCheck._closed_1" = { s("Grind") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_grindlintcheck_closed_10 "Lean.Grind.grindLintCheck._closed_10" = {
        let v1077_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v1077_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_grindlintcheck_closed_11 "Lean.Grind.grindLintCheck._closed_11" = {
        let x_1 = c_l_lean_grind_grindlintcheck_closed_10();
        let v1075_x_1 = s("#grind_lint");
        let x_2 = ctor(5, [v1075_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_grindlintcheck_closed_18 "Lean.Grind.grindLintCheck._closed_18" = {
        let v1051_x_1 = G_L_LEAN_PARSER_TACTIC_CONFIGITEM.get().clone();
        let v1051_x_2 = c_l_lean_grind_grindlintcheck_closed_10();
        let v1051_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let x_1 = ctor(2, [v1051_x_3.clone(), v1051_x_2.clone(), v1051_x_1.clone()], 0).finish();
        let v1050_x_1 = s("many");
        let x_2 = f_l_lean_name_mkstr1(v1050_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_grindlintcheck_closed_21 "Lean.Grind.grindLintCheck._closed_21" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_grindlintcheck_closed_35 "Lean.Grind.grindLintCheck._closed_35" = {
        let v1067_x_1 = s("ident");
        let v1068_x_1 = f_l_lean_name_mkstr1(v1067_x_1.clone());
        let x_1 = ctor(0, [v1068_x_1.clone()], 0).finish();
        let v1065_x_1 = s("many1");
        let x_2 = f_l_lean_name_mkstr1(v1065_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_grindlintcheck_closed_5 "Lean.Grind.grindLintCheck._closed_5" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.grindLintInspect", module = "Init.Grind.Lint")] pub c_l_lean_grind_grindlintinspect "Lean.Grind.grindLintInspect" = {
        let v1084_x_1 = c_l_lean_grind_grindlintcheck_closed_35();
        let v1083_x_1 = c_l_lean_grind_grindlintcheck_closed_18();
        let v1081_x_1 = 0u8;
        let v1081_x_2 = s("inspect");
        let v1082_x_1 = ctor(6, [v1081_x_2.clone()], 1).u8(0, v1081_x_1).finish();
        let v1082_x_2 = c_l_lean_grind_grindlintcheck_closed_11();
        let v1082_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1083_x_2 = ctor(2, [v1082_x_3.clone(), v1082_x_2.clone(), v1082_x_1.clone()], 0).finish();
        let v1083_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1084_x_2 = ctor(2, [v1083_x_3.clone(), v1083_x_2.clone(), v1083_x_1.clone()], 0).finish();
        let v1084_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1085_x_1 = ctor(2, [v1084_x_3.clone(), v1084_x_2.clone(), v1084_x_1.clone()], 0).finish();
        let v1085_x_2 = nat(1022);
        let v1079_x_1 = s("grindLintInspect");
        let v1079_x_2 = c_l_lean_grind_grindlintcheck_closed_1();
        let v1079_x_3 = c_l_lean_grind_grindlintcheck_closed_0();
        let v1085_x_3 = f_l_lean_name_mkstr3(v1079_x_3.clone(), v1079_x_2.clone(), v1079_x_1.clone());
        ctor(3, [v1085_x_3.clone(), v1085_x_2.clone(), v1085_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.grindLintMute", module = "Init.Grind.Lint")] pub c_l_lean_grind_grindlintmute "Lean.Grind.grindLintMute" = {
        let v1091_x_1 = c_l_lean_grind_grindlintcheck_closed_35();
        let v1089_x_1 = 0u8;
        let v1089_x_2 = s("mute");
        let v1090_x_1 = ctor(6, [v1089_x_2.clone()], 1).u8(0, v1089_x_1).finish();
        let v1090_x_2 = c_l_lean_grind_grindlintcheck_closed_11();
        let v1090_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1091_x_2 = ctor(2, [v1090_x_3.clone(), v1090_x_2.clone(), v1090_x_1.clone()], 0).finish();
        let v1091_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1092_x_1 = ctor(2, [v1091_x_3.clone(), v1091_x_2.clone(), v1091_x_1.clone()], 0).finish();
        let v1092_x_2 = nat(1022);
        let v1087_x_1 = s("grindLintMute");
        let v1087_x_2 = c_l_lean_grind_grindlintcheck_closed_1();
        let v1087_x_3 = c_l_lean_grind_grindlintcheck_closed_0();
        let v1092_x_3 = f_l_lean_name_mkstr3(v1087_x_3.clone(), v1087_x_2.clone(), v1087_x_1.clone());
        ctor(3, [v1092_x_3.clone(), v1092_x_2.clone(), v1092_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.grindLintSkip", module = "Init.Grind.Lint")] pub c_l_lean_grind_grindlintskip "Lean.Grind.grindLintSkip" = {
        let v1095_x_1 = c_l_lean_grind_grindlintcheck_closed_35();
        let v1101_x_1 = 0u8;
        let v1101_x_2 = s("suffix");
        let v1102_x_1 = ctor(6, [v1101_x_2.clone()], 1).u8(0, v1101_x_1).finish();
        let v1102_x_2 = c_l_lean_grind_grindlintcheck_closed_10();
        let v1102_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1103_x_1 = ctor(2, [v1102_x_3.clone(), v1102_x_2.clone(), v1102_x_1.clone()], 0).finish();
        let v1103_x_2 = c_l_lean_grind_grindlintcheck_closed_21();
        let v1104_x_1 = ctor(1, [v1103_x_2.clone(), v1103_x_1.clone()], 0).finish();
        let v1098_x_1 = 0u8;
        let v1098_x_2 = s("skip");
        let v1099_x_1 = ctor(6, [v1098_x_2.clone()], 1).u8(0, v1098_x_1).finish();
        let v1099_x_2 = c_l_lean_grind_grindlintcheck_closed_11();
        let v1099_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1104_x_2 = ctor(2, [v1099_x_3.clone(), v1099_x_2.clone(), v1099_x_1.clone()], 0).finish();
        let v1104_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1095_x_2 = ctor(2, [v1104_x_3.clone(), v1104_x_2.clone(), v1104_x_1.clone()], 0).finish();
        let v1095_x_3 = c_l_lean_grind_grindlintcheck_closed_5();
        let v1096_x_1 = ctor(2, [v1095_x_3.clone(), v1095_x_2.clone(), v1095_x_1.clone()], 0).finish();
        let v1096_x_2 = nat(1022);
        let v1094_x_1 = s("grindLintSkip");
        let v1094_x_2 = c_l_lean_grind_grindlintcheck_closed_1();
        let v1094_x_3 = c_l_lean_grind_grindlintcheck_closed_0();
        let v1096_x_3 = f_l_lean_name_mkstr3(v1094_x_3.clone(), v1094_x_2.clone(), v1094_x_1.clone());
        ctor(3, [v1096_x_3.clone(), v1096_x_2.clone(), v1096_x_1.clone()], 0).finish()
    } }
}
