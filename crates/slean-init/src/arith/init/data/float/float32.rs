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
#[lean_obj::lean_export("Float32.nan")]
pub fn nan() -> f32 {
    f32::from_bits(crate::gen_constants::c_l_float32_model_nan())
}

/// `Float32.inf`: `.ofModel .inf`.
#[lean_obj::lean_export("Float32.inf")]
pub fn inf() -> f32 {
    f32::from_bits(crate::gen_constants::c_l_float32_model_inf())
}

/// `instInhabitedFloat32`: `UInt64.toFloat32 0`.
#[lean_obj::lean_export("instInhabitedFloat32")]
pub fn inst_inhabited_float32() -> f32 {
    0.0
}

/// `Float32.abs` (`@[extern "fabsf"]`): the sign bit cleared.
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
