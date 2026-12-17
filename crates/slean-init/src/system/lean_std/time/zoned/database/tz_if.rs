//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("panic._at_._private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.toUInt32.spec_0._boxed_const_1", module = "Std.Time.Zoned.Database.TzIf")] pub c_l_panic_at_00_private_std_time_zoned_database_tzif_0_std_time_timezone_tzif_touint32_spec_0_boxed_const_1 "panic._at_._private.Std.Time.Zoned.Database.TzIf.0.Std.Time.TimeZone.TZif.toUInt32.spec_0._boxed_const_1" = {
        let x_1 = 0u32;
        boxed(x_1 as usize)
    } }
}
