//! slean-rt-std's float entries against slean-rt's C entries (the code they replace).

use lean_obj::ffi::{as_raw, from_raw};
use lean_obj::{Int, LString};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_rt::lean::*;
use slean_rt_std::float as f;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

const FLOATS: &[f64] = &[
    0.0,
    -0.0,
    1.0,
    -1.5,
    0.1,
    1e-310,
    123456789.123456789,
    1e300,
    f64::MAX,
    f64::MIN_POSITIVE,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
];

fn same_bits(a: f64, b: f64) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

/// spec 010 FR3: the safe float entries print, split and scale as the C entries do.
#[test]
fn float_entries_match_the_runtime() {
    let exps: Vec<Int> = [0i64, 1, -1, 10, -1074, 1023, 2000, -2000]
        .iter()
        .map(|&e| Int::from_i64(e))
        .chain([
            Int::from_parts(false, &[0, 1]),
            Int::from_parts(true, &[0, 1]),
        ])
        .collect();
    for &x in FLOATS {
        // SAFETY: owned results; borrowed exponents.
        unsafe {
            let want: LString = from_raw(lean_float_to_string(x));
            assert_eq!(
                f::float_to_string(x).as_bytes(),
                want.as_bytes(),
                "toString {x}"
            );
            let y = x as f32;
            let want: LString = from_raw(lean_float32_to_string(y));
            assert_eq!(
                f::float32_to_string(y).as_bytes(),
                want.as_bytes(),
                "Float32.toString {y}"
            );
            let want: Prod<Boxed<f64>, Int> = from_raw(lean_float_frexp(x));
            let got = f::float_frexp(x);
            assert!(same_bits(got.fst().get(), want.fst().get()), "frexp {x}");
            assert_eq!(
                got.snd().to_i64(),
                want.snd().to_i64(),
                "frexp exponent {x}"
            );
            let want: Prod<Boxed<f32>, Int> = from_raw(lean_float32_frexp(y));
            let got = f::float32_frexp(y);
            assert!(
                same_bits(got.fst().get() as f64, want.fst().get() as f64),
                "Float32.frexp {y}"
            );
            assert_eq!(
                got.snd().to_i64(),
                want.snd().to_i64(),
                "Float32.frexp exponent {y}"
            );
            for e in &exps {
                assert!(
                    same_bits(f::float_scaleb(x, e), lean_float_scaleb(x, as_raw(e))),
                    "scaleB {x} {e:?}"
                );
                assert!(
                    same_bits(
                        f::float32_scaleb(y, e) as f64,
                        lean_float32_scaleb(y, as_raw(e)) as f64
                    ),
                    "Float32.scaleB {y} {e:?}"
                );
            }
        }
    }
}
