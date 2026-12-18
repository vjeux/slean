//! Std/Data/DTreeMap/Internal/Def.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Internal.delta", module = "Std.Data.DTreeMap.Internal.Def")] pub c_l_std_dtreemap_internal_delta "Std.DTreeMap.Internal.delta" = {
        let x_1 = boxed(3);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Internal.ratio", module = "Std.Data.DTreeMap.Internal.Def")] pub c_l_std_dtreemap_internal_ratio "Std.DTreeMap.Internal.ratio" = {
        let x_1 = boxed(2);
        x_1
    } }
}
