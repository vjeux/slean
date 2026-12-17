//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instTransLe", module = "Init.Data.Int.Order")] pub c_l_int_insttransle "Int.instTransLe" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instTransLeLt", module = "Init.Data.Int.Order")] pub c_l_int_insttranslelt "Int.instTransLeLt" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instTransLt", module = "Init.Data.Int.Order")] pub c_l_int_insttranslt "Int.instTransLt" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instTransLtLe", module = "Init.Data.Int.Order")] pub c_l_int_insttransltle "Int.instTransLtLe" = { boxed(0) } }
}
