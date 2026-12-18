//! Std/WP/EStack.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.EStackEnd.mk", module = "Std.WP.EStack")] pub c_l_std_wp_estackend_mk "Std.WP.EStackEnd.mk" = {
        let x_1 = boxed(0);
        x_1
    } }
}
