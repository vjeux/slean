//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_TACTIC_GRINDPARAM: lean_obj::Obj = "l_Lean_Parser_Tactic_grindParam";
        pub static G_L_LEAN_PARSER_TACTIC_GRIND_GRINDSEQ: lean_obj::Obj = "l_Lean_Parser_Tactic_Grind_grindSeq";
        pub static G_L_LEAN_PARSER_TACTIC_OPTCONFIG: lean_obj::Obj = "l_Lean_Parser_Tactic_optConfig";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.cutsat", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_cutsat "Lean.Parser.Tactic.cutsat" = {
        let v2707_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2706_x_1 = 0u8;
        let v2706_x_2 = c_l_lean_parser_tactic_cutsat_closed_0();
        let v2707_x_2 = ctor(6, [v2706_x_2.clone()], 1).u8(0, v2706_x_1).finish();
        let v2707_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v2708_x_1 = ctor(2, [v2707_x_3.clone(), v2707_x_2.clone(), v2707_x_1.clone()], 0).finish();
        let v2708_x_2 = nat(1022);
        let v2705_x_1 = c_l_lean_parser_tactic_cutsat_closed_0();
        let v2705_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v2705_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v2705_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v2708_x_3 = f_l_lean_name_mkstr4(v2705_x_4.clone(), v2705_x_3.clone(), v2705_x_2.clone(), v2705_x_1.clone());
        ctor(3, [v2708_x_3.clone(), v2708_x_2.clone(), v2708_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_cutsat_closed_0 "Lean.Parser.Tactic.cutsat._closed_0" = { s("cutsat") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grind", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_grind "Lean.Parser.Tactic.grind" = {
        let v2996_x_1 = G_L_LEAN_PARSER_TACTIC_GRIND_GRINDSEQ.get().clone();
        let v2996_x_2 = c_l_lean_parser_tactic_grind_closed_31();
        let v2996_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v2997_x_1 = ctor(2, [v2996_x_3.clone(), v2996_x_2.clone(), v2996_x_1.clone()], 0).finish();
        let v2997_x_2 = c_l_lean_parser_tactic_grind_closed_10();
        let v2998_x_1 = ctor(1, [v2997_x_2.clone(), v2997_x_1.clone()], 0).finish();
        let v2994_x_1 = c_l_lean_parser_tactic_grind_closed_28();
        let v2980_x_1 = c_l_lean_parser_tactic_grind_closed_13();
        let v3003_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v3002_x_1 = 0u8;
        let v3002_x_2 = c_l_lean_parser_tactic_grind_closed_3();
        let v3003_x_2 = ctor(6, [v3002_x_2.clone()], 1).u8(0, v3002_x_1).finish();
        let v3003_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v2980_x_2 = ctor(2, [v3003_x_3.clone(), v3003_x_2.clone(), v3003_x_1.clone()], 0).finish();
        let v2980_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v2994_x_2 = ctor(2, [v2980_x_3.clone(), v2980_x_2.clone(), v2980_x_1.clone()], 0).finish();
        let v2994_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v2998_x_2 = ctor(2, [v2994_x_3.clone(), v2994_x_2.clone(), v2994_x_1.clone()], 0).finish();
        let v2998_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v2999_x_1 = ctor(2, [v2998_x_3.clone(), v2998_x_2.clone(), v2998_x_1.clone()], 0).finish();
        let v2999_x_2 = nat(1022);
        let v3000_x_1 = c_l_lean_parser_tactic_grind_closed_3();
        let v3000_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v3000_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v3000_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v2999_x_3 = f_l_lean_name_mkstr4(v3000_x_4.clone(), v3000_x_3.clone(), v3000_x_2.clone(), v3000_x_1.clone());
        ctor(3, [v2999_x_3.clone(), v2999_x_2.clone(), v2999_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_0 "Lean.Parser.Tactic.grind._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_1 "Lean.Parser.Tactic.grind._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_10 "Lean.Parser.Tactic.grind._closed_10" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_13 "Lean.Parser.Tactic.grind._closed_13" = {
        let v2979_x_1 = 0u8;
        let v2979_x_2 = s(" only");
        let x_1 = ctor(6, [v2979_x_2.clone()], 1).u8(0, v2979_x_1).finish();
        let x_2 = c_l_lean_parser_tactic_grind_closed_10();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_2 "Lean.Parser.Tactic.grind._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_28 "Lean.Parser.Tactic.grind._closed_28" = {
        let v2992_x_1 = s("]");
        let v2993_x_1 = ctor(5, [v2992_x_1.clone()], 0).finish();
        let v2988_x_1 = 0u8;
        let v2987_x_1 = s(", ");
        let v2988_x_2 = ctor(5, [v2987_x_1.clone()], 0).finish();
        let v2988_x_3 = s(",");
        let v2988_x_4 = G_L_LEAN_PARSER_TACTIC_GRINDPARAM.get().clone();
        let v2989_x_1 = ctor(10, [v2988_x_4.clone(), v2988_x_3.clone(), v2988_x_2.clone()], 1).u8(0, v2988_x_1).finish();
        let v2984_x_1 = s("withoutPosition");
        let v2989_x_2 = f_l_lean_name_mkstr1(v2984_x_1.clone());
        let v2990_x_1 = ctor(1, [v2989_x_2.clone(), v2989_x_1.clone()], 0).finish();
        let v2982_x_1 = s(" [");
        let v2990_x_2 = ctor(5, [v2982_x_1.clone()], 0).finish();
        let v2990_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v2993_x_2 = ctor(2, [v2990_x_3.clone(), v2990_x_2.clone(), v2990_x_1.clone()], 0).finish();
        let v2993_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let x_1 = ctor(2, [v2993_x_3.clone(), v2993_x_2.clone(), v2993_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_grind_closed_10();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_3 "Lean.Parser.Tactic.grind._closed_3" = { s("grind") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_31 "Lean.Parser.Tactic.grind._closed_31" = { let x_1 = s(" => "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_closed_6 "Lean.Parser.Tactic.grind._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grind_linarith", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_grind_linarith_2 "Lean.Parser.Tactic.grind_linarith" = {
        let v3291_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v3289_x_1 = 0u8;
        let v3289_x_2 = c_l_lean_parser_tactic_grind_linarith_closed_0_2();
        let v3291_x_2 = ctor(6, [v3289_x_2.clone()], 1).u8(0, v3289_x_1).finish();
        let v3291_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3292_x_1 = ctor(2, [v3291_x_3.clone(), v3291_x_2.clone(), v3291_x_1.clone()], 0).finish();
        let v3292_x_2 = nat(1022);
        let v3287_x_1 = c_l_lean_parser_tactic_grind_linarith_closed_0_2();
        let v3287_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v3287_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v3287_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v3292_x_3 = f_l_lean_name_mkstr4(v3287_x_4.clone(), v3287_x_3.clone(), v3287_x_2.clone(), v3287_x_1.clone());
        ctor(3, [v3292_x_3.clone(), v3292_x_2.clone(), v3292_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_linarith_closed_0_2 "Lean.Parser.Tactic.grind_linarith._closed_0" = { s("grind_linarith") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grind_order", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_grind_order "Lean.Parser.Tactic.grind_order" = {
        let v3318_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v3317_x_1 = 0u8;
        let v3317_x_2 = c_l_lean_parser_tactic_grind_order_closed_0();
        let v3318_x_2 = ctor(6, [v3317_x_2.clone()], 1).u8(0, v3317_x_1).finish();
        let v3318_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3319_x_1 = ctor(2, [v3318_x_3.clone(), v3318_x_2.clone(), v3318_x_1.clone()], 0).finish();
        let v3319_x_2 = nat(1022);
        let v3316_x_1 = c_l_lean_parser_tactic_grind_order_closed_0();
        let v3316_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v3316_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v3316_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v3319_x_3 = f_l_lean_name_mkstr4(v3316_x_4.clone(), v3316_x_3.clone(), v3316_x_2.clone(), v3316_x_1.clone());
        ctor(3, [v3319_x_3.clone(), v3319_x_2.clone(), v3319_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_order_closed_0 "Lean.Parser.Tactic.grind_order._closed_0" = { s("grind_order") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grindNorm", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_grindnorm "Lean.Parser.Tactic.grindNorm" = {
        let v3598_x_1 = 0u8;
        let v3598_x_2 = c_l_lean_parser_tactic_grindnorm_closed_15();
        let v3599_x_1 = ctor(6, [v3598_x_2.clone()], 1).u8(0, v3598_x_1).finish();
        let v3597_x_1 = c_l_lean_parser_tactic_grindnorm_closed_15();
        let v3597_x_2 = c_l_lean_parser_tactic_grindnorm_closed_11();
        let v3599_x_2 = f_l_lean_name_mkstr2(v3597_x_2.clone(), v3597_x_1.clone());
        let v3599_x_3 = c_l_lean_parser_tactic_grindnorm_closed_15();
        let v3600_x_1 = ctor(9, [v3599_x_3.clone(), v3599_x_2.clone(), v3599_x_1.clone()], 0).finish();
        let v3595_x_1 = 0u8;
        let v3595_x_2 = c_l_lean_parser_tactic_grindnorm_closed_10();
        let v3596_x_1 = ctor(6, [v3595_x_2.clone()], 1).u8(0, v3595_x_1).finish();
        let v3594_x_1 = c_l_lean_parser_tactic_grindnorm_closed_10();
        let v3594_x_2 = c_l_lean_parser_tactic_grindnorm_closed_11();
        let v3596_x_2 = f_l_lean_name_mkstr2(v3594_x_2.clone(), v3594_x_1.clone());
        let v3596_x_3 = c_l_lean_parser_tactic_grindnorm_closed_10();
        let v3600_x_2 = ctor(9, [v3596_x_3.clone(), v3596_x_2.clone(), v3596_x_1.clone()], 0).finish();
        let v3612_x_1 = s("orelse");
        let v3600_x_3 = f_l_lean_name_mkstr1(v3612_x_1.clone());
        let v3602_x_1 = ctor(2, [v3600_x_3.clone(), v3600_x_2.clone(), v3600_x_1.clone()], 0).finish();
        let v3609_x_1 = s("colGt");
        let v3610_x_1 = f_l_lean_name_mkstr1(v3609_x_1.clone());
        let v3602_x_2 = ctor(0, [v3610_x_1.clone()], 0).finish();
        let v3602_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3603_x_1 = ctor(2, [v3602_x_3.clone(), v3602_x_2.clone(), v3602_x_1.clone()], 0).finish();
        let v3603_x_2 = c_l_lean_parser_tactic_grind_closed_10();
        let v3604_x_1 = ctor(1, [v3603_x_2.clone(), v3603_x_1.clone()], 0).finish();
        let v3607_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v3606_x_1 = 0u8;
        let v3606_x_2 = s("grind_norm");
        let v3607_x_2 = ctor(6, [v3606_x_2.clone()], 1).u8(0, v3606_x_1).finish();
        let v3607_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3604_x_2 = ctor(2, [v3607_x_3.clone(), v3607_x_2.clone(), v3607_x_1.clone()], 0).finish();
        let v3604_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3605_x_1 = ctor(2, [v3604_x_3.clone(), v3604_x_2.clone(), v3604_x_1.clone()], 0).finish();
        let v3605_x_2 = nat(1022);
        let v3593_x_1 = s("grindNorm");
        let v3593_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v3593_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v3593_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v3605_x_3 = f_l_lean_name_mkstr4(v3593_x_4.clone(), v3593_x_3.clone(), v3593_x_2.clone(), v3593_x_1.clone());
        ctor(3, [v3605_x_3.clone(), v3605_x_2.clone(), v3605_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindnorm_closed_10 "Lean.Parser.Tactic.grindNorm._closed_10" = { s(" sym") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindnorm_closed_11 "Lean.Parser.Tactic.grindNorm._closed_11" = { s("token") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindnorm_closed_15 "Lean.Parser.Tactic.grindNorm._closed_15" = { s(" check") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grindTrace", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_grindtrace "Lean.Parser.Tactic.grindTrace" = {
        let v3625_x_1 = c_l_lean_parser_tactic_grind_closed_28();
        let v3624_x_1 = c_l_lean_parser_tactic_grind_closed_13();
        let v3623_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v3622_x_1 = 0u8;
        let v3622_x_2 = s("grind?");
        let v3623_x_2 = ctor(6, [v3622_x_2.clone()], 1).u8(0, v3622_x_1).finish();
        let v3623_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3624_x_2 = ctor(2, [v3623_x_3.clone(), v3623_x_2.clone(), v3623_x_1.clone()], 0).finish();
        let v3624_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3625_x_2 = ctor(2, [v3624_x_3.clone(), v3624_x_2.clone(), v3624_x_1.clone()], 0).finish();
        let v3625_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3626_x_1 = ctor(2, [v3625_x_3.clone(), v3625_x_2.clone(), v3625_x_1.clone()], 0).finish();
        let v3626_x_2 = nat(1022);
        let v3620_x_1 = s("grindTrace");
        let v3620_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v3620_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v3620_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v3626_x_3 = f_l_lean_name_mkstr4(v3620_x_4.clone(), v3620_x_3.clone(), v3620_x_2.clone(), v3620_x_1.clone());
        ctor(3, [v3626_x_3.clone(), v3626_x_2.clone(), v3626_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grobner", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_grobner "Lean.Parser.Tactic.grobner" = {
        let v3630_x_1 = c_l_lean_parser_tactic_grind_closed_28();
        let v3629_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v3628_x_1 = 0u8;
        let v3628_x_2 = c_l_lean_parser_tactic_grobner_closed_0();
        let v3629_x_2 = ctor(6, [v3628_x_2.clone()], 1).u8(0, v3628_x_1).finish();
        let v3629_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3630_x_2 = ctor(2, [v3629_x_3.clone(), v3629_x_2.clone(), v3629_x_1.clone()], 0).finish();
        let v3630_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3631_x_1 = ctor(2, [v3630_x_3.clone(), v3630_x_2.clone(), v3630_x_1.clone()], 0).finish();
        let v3631_x_2 = nat(1022);
        let v3627_x_1 = c_l_lean_parser_tactic_grobner_closed_0();
        let v3627_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v3627_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v3627_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v3631_x_3 = f_l_lean_name_mkstr4(v3627_x_4.clone(), v3627_x_3.clone(), v3627_x_2.clone(), v3627_x_1.clone());
        ctor(3, [v3631_x_3.clone(), v3631_x_2.clone(), v3631_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grobner_closed_0 "Lean.Parser.Tactic.grobner._closed_0" = { s("grobner") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.lia", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_lia "Lean.Parser.Tactic.lia" = {
        let v3780_x_1 = c_l_lean_parser_tactic_grind_closed_28();
        let v3779_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v3778_x_1 = 0u8;
        let v3778_x_2 = c_l_lean_parser_tactic_lia_closed_0();
        let v3779_x_2 = ctor(6, [v3778_x_2.clone()], 1).u8(0, v3778_x_1).finish();
        let v3779_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3780_x_2 = ctor(2, [v3779_x_3.clone(), v3779_x_2.clone(), v3779_x_1.clone()], 0).finish();
        let v3780_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v3781_x_1 = ctor(2, [v3780_x_3.clone(), v3780_x_2.clone(), v3780_x_1.clone()], 0).finish();
        let v3781_x_2 = nat(1022);
        let v3777_x_1 = c_l_lean_parser_tactic_lia_closed_0();
        let v3777_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v3777_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v3777_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v3781_x_3 = f_l_lean_name_mkstr4(v3777_x_4.clone(), v3777_x_3.clone(), v3777_x_2.clone(), v3777_x_1.clone());
        ctor(3, [v3781_x_3.clone(), v3781_x_2.clone(), v3781_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_lia_closed_0 "Lean.Parser.Tactic.lia._closed_0" = { s("lia") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.sym", module = "Init.Grind.Tactics")] pub c_l_lean_parser_tactic_sym "Lean.Parser.Tactic.sym" = {
        let v4656_x_1 = G_L_LEAN_PARSER_TACTIC_GRIND_GRINDSEQ.get().clone();
        let v4655_x_1 = c_l_lean_parser_tactic_grind_closed_31();
        let v4654_x_1 = c_l_lean_parser_tactic_grind_closed_28();
        let v4653_x_1 = c_l_lean_parser_tactic_grind_closed_13();
        let v4652_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v4651_x_1 = 0u8;
        let v4651_x_2 = c_l_lean_parser_tactic_sym_closed_0();
        let v4652_x_2 = ctor(6, [v4651_x_2.clone()], 1).u8(0, v4651_x_1).finish();
        let v4652_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v4653_x_2 = ctor(2, [v4652_x_3.clone(), v4652_x_2.clone(), v4652_x_1.clone()], 0).finish();
        let v4653_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v4654_x_2 = ctor(2, [v4653_x_3.clone(), v4653_x_2.clone(), v4653_x_1.clone()], 0).finish();
        let v4654_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v4655_x_2 = ctor(2, [v4654_x_3.clone(), v4654_x_2.clone(), v4654_x_1.clone()], 0).finish();
        let v4655_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v4656_x_2 = ctor(2, [v4655_x_3.clone(), v4655_x_2.clone(), v4655_x_1.clone()], 0).finish();
        let v4656_x_3 = c_l_lean_parser_tactic_grind_closed_6();
        let v4657_x_1 = ctor(2, [v4656_x_3.clone(), v4656_x_2.clone(), v4656_x_1.clone()], 0).finish();
        let v4657_x_2 = nat(1022);
        let v4650_x_1 = c_l_lean_parser_tactic_sym_closed_0();
        let v4650_x_2 = c_l_lean_parser_tactic_grind_closed_2();
        let v4650_x_3 = c_l_lean_parser_tactic_grind_closed_1();
        let v4650_x_4 = c_l_lean_parser_tactic_grind_closed_0();
        let v4657_x_3 = f_l_lean_name_mkstr4(v4650_x_4.clone(), v4650_x_3.clone(), v4650_x_2.clone(), v4650_x_1.clone());
        ctor(3, [v4657_x_3.clone(), v4657_x_2.clone(), v4657_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_sym_closed_0 "Lean.Parser.Tactic.sym._closed_0" = { s("sym") } }
}
