//! The closed constants of `Std.Time.Zoned.Database.TzIf` (src/Std/Time/Zoned/Database/TzIf.lean,
//! Lean v4.37.0, spec 016): `toUInt32`'s panic default and the private `termInt32`/`termInt64`
//! syntaxes' parser descriptors, transcribed from the IR (`cargo xtask const-check --emit`).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("panic._at_._private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.toUInt32.spec_0._boxed_const_1", module = "Std.Time.Zoned.Database.TzIf")] pub c_l_panic_at_00_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_touint32_spec_0_boxed_const_1 "panic._at_._private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.toUInt32.spec_0._boxed_const_1" = {
        let x_1 = 0u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32", module = "Std.Time.Zoned.Database.TzIf")] pub c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_23();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_0 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_1 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_1" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_10 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_10" = {
        let x_1 = s("TzIf");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_11 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_11" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_10();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_12 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_12" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_11();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_13 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_13" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_2();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_12();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_14 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_14" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_4();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_13();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_15 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_15" = {
        let x_1 = s("TimeZone");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_16 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_16" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_15();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_14();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_17 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_17" = {
        let x_1 = s("TZif");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_18 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_18" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_17();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_19 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_19" = {
        let x_1 = s("termInt32");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_2 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_2" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_20 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_20" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_19();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_18();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_21 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_21" = {
        let x_1 = s("Int32");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_22 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_22" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_21();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_23 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_23" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_22();
        let x_2 = boxed(1024);
        let x_3 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_20();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_3 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_3" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_2();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_4 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_4" = {
        let x_1 = s("Time");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_5 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_5" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_4();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_3();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_6 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_6" = {
        let x_1 = s("Zoned");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_7 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_7" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_6();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_5();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_8 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_8" = {
        let x_1 = s("Database");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_9 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt32._closed_9" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_8();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt64", module = "Std.Time.Zoned.Database.TzIf")] pub c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt64" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_4();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_0 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt64._closed_0" = {
        let x_1 = s("termInt64");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_1 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt64._closed_1" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_0();
        let x_2 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint32_closed_18();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_2 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt64._closed_2" = {
        let x_1 = s("Int64");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_3 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt64._closed_3" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_4 "_private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.termInt64._closed_4" = {
        let x_1 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_3();
        let x_2 = boxed(1024);
        let x_3 = c_l_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_termint64_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
