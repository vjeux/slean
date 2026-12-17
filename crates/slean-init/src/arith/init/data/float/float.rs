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
#[lean_obj::lean_export("Float.nan")]
pub fn nan() -> f64 {
    f64::from_bits(crate::gen_constants::c_l_float_model_nan())
}

/// `Float.inf`: `.ofModel .inf`.
#[lean_obj::lean_export("Float.inf")]
pub fn inf() -> f64 {
    f64::from_bits(crate::gen_constants::c_l_float_model_inf())
}

/// `instInhabitedFloat`: `UInt64.toFloat 0`.
#[lean_obj::lean_export("instInhabitedFloat")]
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
pub fn abs(x: f64) -> f64 {
    x.abs()
}
