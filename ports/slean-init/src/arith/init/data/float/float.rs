//! `Init.Data.Float.Float` (src/Init/Data/Float/Float.lean, Lean v4.36.0): the constants of the
//! module that compiled code reads (`Float.nan`, `Float.inf`, `instInhabitedFloat`) and
//! `Float.repr`.
//!
//! `Float.ofModel` is `lean_float_of_bits`, so `Float.nan` and `Float.inf` are the model's bits
//! (the generated `Float.Model.nan`/`inf`, `pack` of the special values) as a `double`.

use lean_obj::{LString, Nat};
use lean_types::init::data::format::basic::{Format, FormatApi};

lean_obj::import! {
    /// `Float.toString` (`lean_float_to_string`, the runtime's).
    fn float_to_string(a: f64) -> LString = "lean_float_to_string"(a);
}

/// `Float.nan`: `.ofModel .nan`.
#[lean_obj::lean_export("Float.nan", module = "Init.Data.Float.Float")]
pub fn nan() -> f64 {
    f64::from_bits(
        crate::arith::init::data::float::model::float::lean_consts::c_l_float_model_nan(),
    )
}

/// `Float.inf`: `.ofModel .inf`.
#[lean_obj::lean_export("Float.inf", module = "Init.Data.Float.Float")]
pub fn inf() -> f64 {
    f64::from_bits(
        crate::arith::init::data::float::model::float::lean_consts::c_l_float_model_inf(),
    )
}

/// `instInhabitedFloat`: `UInt64.toFloat 0`.
#[lean_obj::lean_export("instInhabitedFloat", module = "Init.Data.Float.Float")]
pub fn inst_inhabited_float() -> f64 {
    0.0
}

/// `Float.repr n prec`: `toString n`, in parentheses at application precedence when `n < 0`.
#[lean_obj::lean_export("Float.repr", boxed)]
pub fn repr(n: f64, prec: &Nat) -> Format {
    let text = Format::text(float_to_string(n));
    if n < 0.0 {
        crate::core_data::init::data::repr::repr_add_app_paren(text, prec)
    } else {
        text
    }
}

/// `Float.abs` (`@[extern "fabs"]`): the sign bit cleared.
#[lean_obj::lean_export("Float.abs", symbol = "fabs", boxed)]
pub fn abs(x: f64) -> f64 {
    x.abs()
}

/// `instance : Max Float := maxOfLe`'s `max x y` (`_lam_0`): `y` when `x ≤ y`, else `x`.
#[lean_obj::lean_export("instMaxFloat._lam_0", boxed)]
pub fn inst_max_lam_0(x: f64, y: f64) -> f64 {
    if x <= y { y } else { x }
}

/// `instance : Min Float := minOfLe`'s `min x y` (`_lam_0`): `x` when `x ≤ y`, else `y`.
#[lean_obj::lean_export("instMinFloat._lam_0", boxed)]
pub fn inst_min_lam_0(x: f64, y: f64) -> f64 {
    if x <= y { x } else { y }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_float_add_boxed_0() -> lean_obj::closure::Closure = "l_Float_add___boxed" / 2;
        pap fn p_l_float_beq_boxed_0() -> lean_obj::closure::Closure = "l_Float_beq___boxed" / 2;
        pap fn p_l_float_div_boxed_0() -> lean_obj::closure::Closure = "l_Float_div___boxed" / 2;
        pap fn p_l_instmaxfloat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMaxFloat___lam__0___boxed" / 2;
        pap fn p_l_instminfloat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instMinFloat___lam__0___boxed" / 2;
        pap fn p_l_float_mul_boxed_0() -> lean_obj::closure::Closure = "l_Float_mul___boxed" / 2;
        pap fn p_l_float_neg_boxed_0() -> lean_obj::closure::Closure = "l_Float_neg___boxed" / 1;
        pap fn p_l_float_pow_boxed_0() -> lean_obj::closure::Closure = "l_Float_pow___boxed" / 2;
        pap fn p_l_float_repr_boxed_0() -> lean_obj::closure::Closure = "l_Float_repr___boxed" / 2;
        pap fn p_l_float_sub_boxed_0() -> lean_obj::closure::Closure = "l_Float_sub___boxed" / 2;
        pap fn p_l_float_tostring_boxed_0() -> lean_obj::closure::Closure = "l_Float_toString___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instAddFloat", module = "Init.Data.Float.Float")] pub c_l_instaddfloat "instAddFloat" = { obj(p_l_float_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instBEqFloat", module = "Init.Data.Float.Float")] pub c_l_instbeqfloat "instBEqFloat" = { obj(p_l_float_beq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instDivFloat", module = "Init.Data.Float.Float")] pub c_l_instdivfloat "instDivFloat" = { obj(p_l_float_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHomogeneousPowFloat", module = "Init.Data.Float.Float")] pub c_l_insthomogeneouspowfloat "instHomogeneousPowFloat" = { obj(p_l_float_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLEFloat", module = "Init.Data.Float.Float")] pub c_l_instlefloat "instLEFloat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instLTFloat", module = "Init.Data.Float.Float")] pub c_l_instltfloat "instLTFloat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMaxFloat", module = "Init.Data.Float.Float")] pub c_l_instmaxfloat "instMaxFloat" = { obj(p_l_instmaxfloat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMinFloat", module = "Init.Data.Float.Float")] pub c_l_instminfloat "instMinFloat" = { obj(p_l_instminfloat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMulFloat", module = "Init.Data.Float.Float")] pub c_l_instmulfloat "instMulFloat" = { obj(p_l_float_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNegFloat", module = "Init.Data.Float.Float")] pub c_l_instnegfloat "instNegFloat" = { obj(p_l_float_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprAtomFloat", module = "Init.Data.Float.Float")] pub c_l_instrepratomfloat "instReprAtomFloat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprFloat", module = "Init.Data.Float.Float")] pub c_l_instreprfloat "instReprFloat" = { obj(p_l_float_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instSubFloat", module = "Init.Data.Float.Float")] pub c_l_instsubfloat "instSubFloat" = { obj(p_l_float_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringFloat", module = "Init.Data.Float.Float")] pub c_l_insttostringfloat "instToStringFloat" = { obj(p_l_float_tostring_boxed_0()) } }
}
