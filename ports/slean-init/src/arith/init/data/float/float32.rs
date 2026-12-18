//! `Init.Data.Float.Float32` (src/Init/Data/Float/Float32.lean, Lean v4.36.0): the constants of
//! the module that compiled code reads (`Float32.nan`, `Float32.inf`, `instInhabitedFloat32`) and
//! `Float32.repr`, as `Init.Data.Float.Float`'s (`Float32.ofModel` is `lean_float32_of_bits`).

use lean_obj::{LString, Nat};
use lean_types::init::data::format::basic::{Format, FormatApi};

lean_obj::import! {
    /// `Float32.toString` (`lean_float32_to_string`, the runtime's).
    fn float32_to_string(a: f32) -> LString = "lean_float32_to_string"(a);
}

/// `Float32.nan`: `.ofModel .nan`.
#[lean_obj::lean_export("Float32.nan", module = "Init.Data.Float.Float32")]
pub fn nan() -> f32 {
    f32::from_bits(
        crate::arith::init::data::float::model::float32::lean_consts::c_l_float32_model_nan(),
    )
}

/// `Float32.inf`: `.ofModel .inf`.
#[lean_obj::lean_export("Float32.inf", module = "Init.Data.Float.Float32")]
pub fn inf() -> f32 {
    f32::from_bits(
        crate::arith::init::data::float::model::float32::lean_consts::c_l_float32_model_inf(),
    )
}

/// `instInhabitedFloat32`: `UInt64.toFloat32 0`.
#[lean_obj::lean_export("instInhabitedFloat32", module = "Init.Data.Float.Float32")]
pub fn inst_inhabited_float32() -> f32 {
    0.0
}

/// `Float32.abs` (`@[extern "fabsf"]`): the sign bit cleared.
#[lean_obj::lean_export("Float32.abs", symbol = "fabsf", boxed)]
pub fn abs(x: f32) -> f32 {
    x.abs()
}

/// `Float32.repr n prec`: `toString n`, in parentheses at application precedence when `n < 0`.
#[lean_obj::lean_export("Float32.repr", boxed)]
pub fn repr(n: f32, prec: &Nat) -> Format {
    let text = Format::text(float32_to_string(n));
    if n < 0.0 {
        crate::core_data::init::data::repr::repr_add_app_paren(text, prec)
    } else {
        text
    }
}

#[cfg(test)]
mod tests {
    /// spec 002 FR29: `Float.nan`, `Float.inf` and their `Float32` twins are the model's special
    /// values (a quiet NaN, +∞), and the inhabitants are `0`.
    #[test]
    fn floats_special_values_are_the_model_s() {
        let (nan, inf) = (super::super::float::nan(), super::super::float::inf());
        assert!(nan.is_nan());
        assert_eq!(inf, f64::INFINITY);
        assert!(super::nan().is_nan());
        assert_eq!(super::inf(), f32::INFINITY);
        assert_eq!(super::super::float::inst_inhabited_float().to_bits(), 0);
        assert_eq!(super::inst_inhabited_float32().to_bits(), 0);
    }
}

/// `instance : Max Float32 := maxOfLe`'s `max x y` (`_lam_0`): `y` when `x ≤ y`, else `x`.
#[lean_obj::lean_export("instMaxFloat32._lam_0", boxed)]
pub fn inst_max_lam_0(x: f32, y: f32) -> f32 {
    if x <= y { y } else { x }
}

/// `instance : Min Float32 := minOfLe`'s `min x y` (`_lam_0`): `x` when `x ≤ y`, else `y`.
#[lean_obj::lean_export("instMinFloat32._lam_0", boxed)]
pub fn inst_min_lam_0(x: f32, y: f32) -> f32 {
    if x <= y { x } else { y }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_float32_add_boxed_0() -> lean_obj::closure::Closure = "l_Float32_add___boxed" / 2;
        pap fn p_l_float32_beq_boxed_0() -> lean_obj::closure::Closure = "l_Float32_beq___boxed" / 2;
        pap fn p_l_float32_div_boxed_0() -> lean_obj::closure::Closure = "l_Float32_div___boxed" / 2;
        pap fn p_l_instmaxfloat32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxFloat32___lam__0___boxed" / 2;
        pap fn p_l_instminfloat32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinFloat32___lam__0___boxed" / 2;
        pap fn p_l_float32_mul_boxed_0() -> lean_obj::closure::Closure = "l_Float32_mul___boxed" / 2;
        pap fn p_l_float32_neg_boxed_0() -> lean_obj::closure::Closure = "l_Float32_neg___boxed" / 1;
        pap fn p_l_float32_pow_boxed_0() -> lean_obj::closure::Closure = "l_Float32_pow___boxed" / 2;
        pap fn p_l_float32_repr_boxed_0() -> lean_obj::closure::Closure = "l_Float32_repr___boxed" / 2;
        pap fn p_l_float32_sub_boxed_0() -> lean_obj::closure::Closure = "l_Float32_sub___boxed" / 2;
        pap fn p_l_float32_tostring_boxed_0() -> lean_obj::closure::Closure = "l_Float32_toString___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddFloat32", module = "Init.Data.Float.Float32")] pub c_l_instaddfloat32 "instAddFloat32" = { obj(p_l_float32_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instBEqFloat32", module = "Init.Data.Float.Float32")] pub c_l_instbeqfloat32 "instBEqFloat32" = { obj(p_l_float32_beq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivFloat32", module = "Init.Data.Float.Float32")] pub c_l_instdivfloat32 "instDivFloat32" = { obj(p_l_float32_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHomogeneousPowFloat32", module = "Init.Data.Float.Float32")] pub c_l_insthomogeneouspowfloat32 "instHomogeneousPowFloat32" = { obj(p_l_float32_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEFloat32", module = "Init.Data.Float.Float32")] pub c_l_instlefloat32 "instLEFloat32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTFloat32", module = "Init.Data.Float.Float32")] pub c_l_instltfloat32 "instLTFloat32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxFloat32", module = "Init.Data.Float.Float32")] pub c_l_instmaxfloat32 "instMaxFloat32" = { obj(p_l_instmaxfloat32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinFloat32", module = "Init.Data.Float.Float32")] pub c_l_instminfloat32 "instMinFloat32" = { obj(p_l_instminfloat32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulFloat32", module = "Init.Data.Float.Float32")] pub c_l_instmulfloat32 "instMulFloat32" = { obj(p_l_float32_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNegFloat32", module = "Init.Data.Float.Float32")] pub c_l_instnegfloat32 "instNegFloat32" = { obj(p_l_float32_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomFloat32", module = "Init.Data.Float.Float32")] pub c_l_instrepratomfloat32 "instReprAtomFloat32" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprFloat32", module = "Init.Data.Float.Float32")] pub c_l_instreprfloat32 "instReprFloat32" = { obj(p_l_float32_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubFloat32", module = "Init.Data.Float.Float32")] pub c_l_instsubfloat32 "instSubFloat32" = { obj(p_l_float32_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringFloat32", module = "Init.Data.Float.Float32")] pub c_l_insttostringfloat32 "instToStringFloat32" = { obj(p_l_float32_tostring_boxed_0()) } }
}
