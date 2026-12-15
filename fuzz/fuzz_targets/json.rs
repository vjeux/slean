//! `slean_fuzz::targets::json` under libFuzzer.
#![no_main]

/// Lean's compiled `String.quote`, which this target is linked without: `Json.parse` quotes a
/// duplicate object key in its error message, and the key unquoted serves (the argument is owned).
#[unsafe(no_mangle)]
pub extern "C" fn l_String_quote(
    s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    s
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let _ = slean_fuzz::targets::json(data);
});
