//! slean-rt-std's float functions against their recorded results (tests/golden/floats.txt). The
//! results were recorded when these functions matched slean-rt's C entries, the code they replaced
//! (float_parity.rs held that comparison). `SLEAN_BLESS=1` rewrites the file from the current
//! functions.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::Int;
use lean_types::prelude::*;
use slean_rt_full as _;
use slean_rt_std::float as f;
use std::fmt::Write;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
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

/// A float's bits, with every NaN the same.
fn bits(x: f64) -> String {
    if x.is_nan() {
        "nan".to_string()
    } else {
        format!("{:#x}", x.to_bits())
    }
}

fn render() -> String {
    let mut out = String::new();
    let exps: Vec<(String, Int)> = [0i64, 1, -1, 10, -1074, 1023, 2000, -2000]
        .iter()
        .map(|&e| (e.to_string(), Int::from_i64(e)))
        .chain([
            ("2^64".to_string(), Int::from_parts(false, &[0, 1])),
            ("-2^64".to_string(), Int::from_parts(true, &[0, 1])),
        ])
        .collect();
    for &x in FLOATS {
        let y = x as f32;
        let fr = f::float_frexp(x);
        let fr32 = f::float32_frexp(y);
        let _ = writeln!(
            out,
            "{}: toString {:?} Float32.toString {:?} frexp {} {} Float32.frexp {} {}",
            bits(x),
            String::from_utf8_lossy(f::float_to_string(x).as_bytes()),
            String::from_utf8_lossy(f::float32_to_string(y).as_bytes()),
            bits(fr.fst().get()),
            fr.snd()
                .to_i64()
                .map_or("big".to_string(), |e| e.to_string()),
            bits(fr32.fst().get() as f64),
            fr32.snd()
                .to_i64()
                .map_or("big".to_string(), |e| e.to_string()),
        );
        for (en, e) in &exps {
            let _ = writeln!(
                out,
                "{}: scaleB {en} {} Float32.scaleB {en} {}",
                bits(x),
                bits(f::float_scaleb(x, e)),
                bits(f::float32_scaleb(y, e) as f64)
            );
        }
    }
    out
}

/// spec 010 FR3: the safe float functions give the recorded results (Lean's, through slean-rt's
/// C entries when recorded).
#[test]
fn floats_match_the_recorded_results() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/golden/floats.txt");
    let got = render();
    if std::env::var_os("SLEAN_BLESS").is_some() {
        std::fs::write(path, &got).unwrap();
    }
    let want = std::fs::read_to_string(path).unwrap();
    for (n, (g, w)) in got.lines().zip(want.lines()).enumerate() {
        assert_eq!(g, w, "line {}", n + 1);
    }
    assert_eq!(got.lines().count(), want.lines().count(), "line count");
}
