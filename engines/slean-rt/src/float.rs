//! Floats: the entries of Lean's runtime that build objects from `Float`/`Float32` values
//! (printing, `frexp`) or read an `Int` (`scaleB`). Ported from `src/runtime/object.cpp` of Lean
//! v4.36.0 (Copyright Microsoft Corporation, Apache 2.0), as slean-rt had them
//! (engines/slean-rt/src/float.rs), whose C library arithmetic (`frexp`, `scalbn`) they reuse.

use lean_obj::{Int, LString};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_rt_core::float::{frexp, scalbn};

/// `std::to_string(double)`, i.e. `%f`; `NaN` as Lean prints it.
fn to_string_f(x: f64) -> String {
    if x.is_nan() {
        "NaN".into()
    } else if x.is_infinite() {
        if x > 0.0 { "inf".into() } else { "-inf".into() }
    } else {
        format!("{x:.6}")
    }
}

/// `Float.toString a` (`lean_float_to_string`).
pub fn float_to_string(a: f64) -> LString {
    LString::new(&to_string_f(a))
}

/// `Float32.toString a` (`lean_float32_to_string`): printed as the promoted double.
pub fn float32_to_string(a: f32) -> LString {
    LString::new(&to_string_f(a as f64))
}

/// `Float.scaleB a b` (`lean_float_scaleb`): a big exponent gives 0 or infinity.
pub fn float_scaleb(a: f64, b: &Int) -> f64 {
    match b.to_i64() {
        Some(e) if b.parts().is_none() => scalbn(a, e as i32),
        _ if a == 0.0 || b.parts().is_some_and(|(neg, _)| neg) => 0.0,
        _ => a * f64::INFINITY,
    }
}

/// `Float32.scaleB a b` (`lean_float32_scaleb`): the double `scalbn` on the promoted float, then
/// narrowed, as C++ does.
pub fn float32_scaleb(a: f32, b: &Int) -> f32 {
    match b.to_i64() {
        Some(e) if b.parts().is_none() => scalbn(a as f64, e as i32) as f32,
        _ if a == 0.0 || b.parts().is_some_and(|(neg, _)| neg) => 0.0,
        _ => (a as f64 * f64::INFINITY) as f32,
    }
}

/// `Float.frExp a` (`lean_float_frexp`): the exponent is 0 for a value that is not finite.
pub fn float_frexp(a: f64) -> Prod<Boxed<f64>, Int> {
    let (m, e) = frexp(a);
    let e = if a.is_finite() {
        Int::from_i64(e as i64)
    } else {
        Int::from_i64(0)
    };
    Prod::new(Boxed::new(m), e)
}

/// `Float32.frExp a` (`lean_float32_frexp`): the double `frexp` on the promoted float.
pub fn float32_frexp(a: f32) -> Prod<Boxed<f32>, Int> {
    let (m, e) = frexp(a as f64);
    let e = if a.is_finite() {
        Int::from_i64(e as i64)
    } else {
        Int::from_i64(0)
    };
    Prod::new(Boxed::new(m as f32), e)
}
