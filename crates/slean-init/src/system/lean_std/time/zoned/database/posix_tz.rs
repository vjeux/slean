//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Zoned.Database.PosixTz.0.Std.Time.TimeZone.parsePosixTzP._closed_0._boxed_const_1", module = "Std.Time.Zoned.Database.PosixTz")] pub c_l_private_std_time_zoned_database_posixtz_0_std_time_timezone_parseposixtzp_closed_0_boxed_const_1 "_private.Std.Time.Zoned.Database.PosixTz.0.Std.Time.TimeZone.parsePosixTzP._closed_0._boxed_const_1" = {
        let x_1 = 44u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Time.Zoned.Database.PosixTz.0.Std.Time.TimeZone.posixParseName._closed_0._boxed_const_1", module = "Std.Time.Zoned.Database.PosixTz")] pub c_l_private_std_time_zoned_database_posixtz_0_std_time_timezone_posixparsename_closed_0_boxed_const_1 "_private.Std.Time.Zoned.Database.PosixTz.0.Std.Time.TimeZone.posixParseName._closed_0._boxed_const_1" = {
        let x_1 = 60u32;
        boxed(x_1 as usize)
    } }
}
