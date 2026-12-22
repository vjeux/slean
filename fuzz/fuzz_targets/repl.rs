//! `slean_fuzz::targets::repl` under libFuzzer.
#![no_main]

/// Lean's compiled `String.quote`, which this target is linked without: `Json.parse` quotes a
/// duplicate object key in its error message, and the key unquoted serves (the argument is owned).
#[unsafe(no_mangle)]
pub extern "C" fn l_String_quote(
    s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    s
}

/// Lean's compiled `Std.Format.pretty`, which this target is linked without: the REPL renders an
/// error's JSON with it, and an empty text serves (the owned arguments are left alone).
#[unsafe(no_mangle)]
pub extern "C" fn l_Std_Format_pretty(
    _f: *mut slean_rt::lean::lean_object,
    _width: *mut slean_rt::lean::lean_object,
    _indent: *mut slean_rt::lean::lean_object,
    _column: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    // SAFETY: zero bytes of text, and the runtime's allocator needs no setup in this process.
    unsafe { slean_rt::lean::lean_mk_string_from_bytes(c"".as_ptr(), 0) }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let _ = slean_fuzz::targets::repl(data);
});
