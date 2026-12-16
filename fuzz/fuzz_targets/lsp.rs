//! `slean_fuzz::targets::lsp` under libFuzzer.
#![no_main]

/// Lean's compiled `String.quote`, which this target is linked without: `Json.parse` quotes a
/// duplicate object key in its error message, and the key unquoted serves (the argument is owned).
#[unsafe(no_mangle)]
pub extern "C" fn l_String_quote(
    s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    s
}

/// Lean's compiled `IO.Error.toString`, which this target is linked without: the framing puts an
/// error's text into its own, and an empty text serves (the owned argument is left alone).
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_error_to_string(
    _e: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    // SAFETY: zero bytes of text, and the runtime's allocator needs no setup in this process.
    unsafe { slean_rt::lean::lean_mk_string_from_bytes(c"".as_ptr(), 0) }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let _ = slean_fuzz::targets::lsp(data);
});
