//! A stack that ends in the C library's code.

/// That library writes a number at every level, for ever.
#[inline(never)]
pub fn deep_in_c(n: u64) -> i32 {
    let mut buf = [0u8; 64];
    // SAFETY: writes at most 64 bytes, a NUL among them.
    #[cfg(unix)]
    unsafe {
        libc::snprintf(buf.as_mut_ptr().cast(), 64, c"%.17g".as_ptr(), n as f64)
    };
    // SAFETY: as above: 17 digits.
    #[cfg(windows)]
    unsafe {
        unsafe extern "C" {
            fn _gcvt(number: f64, digits: i32, to: *mut std::ffi::c_char) -> *mut std::ffi::c_char;
        }
        _gcvt(n as f64, 17, buf.as_mut_ptr().cast());
    }
    if n == u64::MAX {
        return 0;
    }
    deep_in_c(n + 1) + i32::from(std::hint::black_box(&buf)[0])
}
