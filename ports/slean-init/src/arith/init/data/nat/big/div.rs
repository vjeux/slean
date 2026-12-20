//! Port of Lean v4.38.0-rc2's `src/Init/Data/Nat/Big/Div.lean` (Copyright Lean FRO, Apache 2.0):
//! its computed constants.
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Runtime.Big.decimalBasecaseDigits", module = "Init.Data.Nat.Big.Div")] pub c_l_lean_runtime_big_decimalbasecasedigits "Lean.Runtime.Big.decimalBasecaseDigits" = {
        let x_1 = boxed(64);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Runtime.Big.decimalSplitDigits", module = "Init.Data.Nat.Big.Div")] pub c_l_lean_runtime_big_decimalsplitdigits "Lean.Runtime.Big.decimalSplitDigits" = {
        let x_1 = boxed(160);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Runtime.Big.parseBasecaseDigits", module = "Init.Data.Nat.Big.Div")] pub c_l_lean_runtime_big_parsebasecasedigits "Lean.Runtime.Big.parseBasecaseDigits" = {
        let x_1 = boxed(1024);
        x_1
    } }
}
