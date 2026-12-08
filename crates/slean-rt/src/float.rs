//! Float primitives. Ported from `src/runtime/object.cpp` (Lean 4, Apache 2.0).

use crate::lean::*;

/// C's `frexp`: `x = m * 2^e` with `0.5 <= |m| < 1` (or `m = x` for 0, inf, NaN; `e = 0`).
pub fn frexp(x: f64) -> (f64, i32) {
    if x == 0.0 || !x.is_finite() {
        return (x, 0);
    }
    let bits = x.to_bits();
    let exp = ((bits >> 52) & 0x7ff) as i32;
    if exp == 0 {
        // subnormal: scale into the normal range first
        let (m, e) = frexp(x * f64::from_bits(0x43f0000000000000)); // 2^64
        return (m, e - 64);
    }
    let m = f64::from_bits((bits & !(0x7ffu64 << 52)) | (1022u64 << 52));
    (m, exp - 1022)
}

pub fn frexpf(x: f32) -> (f32, i32) {
    if x == 0.0 || !x.is_finite() {
        return (x, 0);
    }
    let bits = x.to_bits();
    let exp = ((bits >> 23) & 0xff) as i32;
    if exp == 0 {
        let (m, e) = frexpf(x * f32::from_bits(0x5f800000)); // 2^64
        return (m, e - 64);
    }
    let m = f32::from_bits((bits & !(0xffu32 << 23)) | (126u32 << 23));
    (m, exp - 126)
}

/// C's `scalbn(x, n) = x * 2^n`, correctly rounded (musl's algorithm).
pub fn scalbn(mut x: f64, mut n: i32) -> f64 {
    let p1023 = f64::from_bits(0x7fe0000000000000);
    let pm1022 = f64::from_bits(0x0010000000000000);
    let p53 = f64::from_bits(0x4340000000000000);
    if n > 1023 {
        x *= p1023;
        n -= 1023;
        if n > 1023 {
            x *= p1023;
            n -= 1023;
            if n > 1023 {
                n = 1023;
            }
        }
    } else if n < -1022 {
        // make sure final n < -53 to avoid double rounding in the subnormal range
        x *= pm1022 * p53;
        n += 1022 - 53;
        if n < -1022 {
            x *= pm1022 * p53;
            n += 1022 - 53;
            if n < -1022 {
                n = -1022;
            }
        }
    }
    x * f64::from_bits(((0x3ff + n) as u64) << 52)
}

/// `std::to_string(double)`: `%f`.
fn to_string_f(x: f64) -> String {
    if x.is_infinite() {
        return if x > 0.0 { "inf".into() } else { "-inf".into() };
    }
    format!("{x:.6}")
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_float_to_string(a: f64) -> lean_obj_res {
    unsafe {
        crate::string::mk_string(if a.is_nan() {
            "NaN"
        } else {
            return crate::string::mk_string(&to_string_f(a));
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_float32_to_string(a: f32) -> lean_obj_res {
    unsafe {
        if a.is_nan() {
            return crate::string::mk_string("NaN");
        }
        crate::string::mk_string(&to_string_f(a as f64))
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_float_scaleb(a: f64, b: b_lean_obj_arg) -> f64 {
    unsafe {
        if lean_is_scalar(b) {
            scalbn(a, lean_scalar_to_int(b))
        } else if a == 0.0 || crate::nat::mpz_is_neg(b) {
            0.0
        } else {
            a * f64::INFINITY
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_float32_scaleb(a: f32, b: b_lean_obj_arg) -> f32 {
    unsafe {
        if lean_is_scalar(b) {
            // C++ calls the double `scalbn` on the promoted float, then narrows.
            scalbn(a as f64, lean_scalar_to_int(b)) as f32
        } else if a == 0.0 || crate::nat::mpz_is_neg(b) {
            0.0
        } else {
            (a as f64 * f64::INFINITY) as f32
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float_isnan(a: f64) -> u8 {
    a.is_nan() as u8
}
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float_isfinite(a: f64) -> u8 {
    a.is_finite() as u8
}
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float_isinf(a: f64) -> u8 {
    a.is_infinite() as u8
}
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float32_isnan(a: f32) -> u8 {
    a.is_nan() as u8
}
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float32_isfinite(a: f32) -> u8 {
    a.is_finite() as u8
}
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float32_isinf(a: f32) -> u8 {
    a.is_infinite() as u8
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_float_frexp(a: f64) -> lean_obj_res {
    unsafe {
        let (m, e) = frexp(a);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, lean_box_float(m));
        lean_ctor_set(
            r,
            1,
            if a.is_finite() {
                lean_int_to_int(e)
            } else {
                lean_box(0)
            },
        );
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_float32_frexp(a: f32) -> lean_obj_res {
    unsafe {
        // C++ calls the double `frexp` on the promoted float.
        let (m, e) = frexp(a as f64);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, lean_box_float32(m as f32));
        lean_ctor_set(
            r,
            1,
            if a.is_finite() {
                lean_int_to_int(e)
            } else {
                lean_box(0)
            },
        );
        r
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float_of_bits(u: u64) -> f64 {
    let r = f64::from_bits(u);
    if r.is_nan() { f64::NAN } else { r }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float_to_bits(d: f64) -> u64 {
    if d.is_nan() {
        0x7ff8000000000000
    } else {
        d.to_bits()
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float32_of_bits(u: u32) -> f32 {
    let r = f32::from_bits(u);
    if r.is_nan() { f32::NAN } else { r }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_float32_to_bits(d: f32) -> u32 {
    if d.is_nan() { 0x7fc00000 } else { d.to_bits() }
}

/// C++ `ostream << setprecision(p) << x` (i.e. `%.{p}g`).
pub fn format_g(x: f64, p: usize) -> String {
    if x == 0.0 {
        return "0".into();
    }
    let exp = x.abs().log10().floor() as i32;
    let s = format!("{:.*e}", p.saturating_sub(1), x);
    let (mant, e) = s.split_once('e').unwrap();
    let e: i32 = e.parse().unwrap_or(exp);
    if e < -4 || e >= p as i32 {
        let mant = trim_zeros(mant);
        format!("{}e{}{:02}", mant, if e < 0 { '-' } else { '+' }, e.abs())
    } else {
        let decimals = (p as i32 - 1 - e).max(0) as usize;
        trim_zeros(&format!("{x:.decimals$}")).to_string()
    }
}

fn trim_zeros(s: &str) -> &str {
    if s.contains('.') {
        s.trim_end_matches('0').trim_end_matches('.')
    } else {
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frexp_matches_c() {
        assert_eq!(frexp(8.0), (0.5, 4));
        assert_eq!(frexp(-3.0), (-0.75, 2));
        assert_eq!(frexp(5e-324), (0.5, -1073));
        assert_eq!(scalbn(1.0, 1024), f64::INFINITY);
        assert_eq!(scalbn(1.0, -1074), 5e-324);
        assert_eq!(format_g(12.3456, 3), "12.3");
        assert_eq!(format_g(0.000123456, 3), "0.000123");
        assert_eq!(format_g(1234.0, 3), "1.23e+03");
    }
}
