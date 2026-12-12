//! The parts of Lean's C ABI (`lean.h`) the C++ replacements use, from slean-rt's Rust mirror
//! (`slean_rt::lean`, API-only: its out-of-line functions bind to whichever Lean runtime the
//! `slean` binary links), plus the runtime services Lean's C++ code reaches through C++ APIs.

use std::ffi::CStr;

use slean_rt::lean::{
    lean_dec, lean_io_get_num_heartbeats, lean_io_set_heartbeats, lean_uint64_of_nat,
    lean_uint64_to_nat,
};
pub use slean_rt::lean::{lean_is_scalar, lean_object, lean_unbox};

/// `lean_internal_panic`: prints `msg` and aborts.
pub fn internal_panic(msg: &CStr) -> ! {
    // SAFETY: `msg` is a valid NUL-terminated string.
    #[allow(unused_unsafe)]
    unsafe {
        slean_rt::lean::lean_internal_panic(msg.as_ptr())
    }
}

/// The current thread's heartbeat count (the number of small Lean objects allocated, plus
/// explicit additions), C++ `get_num_heartbeats`.
pub fn heartbeats() -> u64 {
    // SAFETY: returns a `Nat` (boxed below 2^63, so nothing is allocated).
    unsafe {
        let n = lean_io_get_num_heartbeats();
        let v = lean_uint64_of_nat(n);
        lean_dec(n);
        v
    }
}

/// C++ `set_heartbeats`.
pub fn set_heartbeats(v: u64) {
    // SAFETY: consumes the `Nat`, returns `()`.
    unsafe {
        let r = lean_io_set_heartbeats(lean_uint64_to_nat(v));
        lean_dec(r);
    }
}

/// C++ `add_heartbeats`.
pub fn add_heartbeats(n: u64) {
    set_heartbeats(heartbeats() + n);
}
