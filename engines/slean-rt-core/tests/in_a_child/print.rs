//! What a run prints.

/// Prints `s` on the bound session's standard output, as `IO.print` does.
pub fn print(s: &str) {
    let s = std::ffi::CString::new(s).unwrap();
    // SAFETY: an owned `Handle` stream's `putStr` applied to a fresh string and the world.
    unsafe {
        use slean_rt_core::lean::*;
        let out = slean_rt_core::io::lean_get_stdout();
        let put = lean_ctor_get(out, 4);
        lean_inc(put);
        lean_dec(out);
        lean_dec(slean_rt_core::apply::lean_apply_2(
            put,
            slean_rt_core::string::lean_mk_string(s.as_ptr()),
            lean_box(0),
        ));
    }
}
