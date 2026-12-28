//! The runtime services Lean's C++ code reaches through C++ APIs, for the C++ replacements:
//! slean-rt's safe functions (spec 003 DEC-4), plus the parts of Lean's C ABI (`lean.h`) other
//! crates name through this module.

use std::ffi::CStr;

pub use slean_rt::lean::{lean_is_scalar, lean_object, lean_unbox};

/// `lean_internal_panic`: prints `INTERNAL PANIC: msg` and exits with code 1.
pub fn internal_panic(msg: &CStr) -> ! {
    slean_rt::object::internal_panic(msg.to_bytes())
}

/// The current thread's heartbeat count (the number of small Lean objects allocated, plus
/// explicit additions), C++ `get_num_heartbeats`.
pub fn heartbeats() -> u64 {
    slean_rt::alloc::get_num_heartbeats()
}

/// C++ `set_heartbeats`.
pub fn set_heartbeats(v: u64) {
    slean_rt::alloc::set_heartbeats(v)
}

/// C++ `add_heartbeats`.
pub fn add_heartbeats(n: u64) {
    slean_rt::alloc::add_heartbeats(n)
}

/// Nothing counts as heartbeats (spec 001 FR5) until this is dropped, but for what's done in [`OffTheCount::but_for`]: what
/// slean makes there is in Lean before, or never, or has counted already.
pub struct OffTheCount(std::cell::Cell<u64>);

impl OffTheCount {
    pub fn from_here() -> OffTheCount {
        OffTheCount(std::cell::Cell::new(heartbeats()))
    }

    /// `f`, which counts.
    pub fn but_for<T>(&self, f: impl FnOnce() -> T) -> T {
        set_heartbeats(self.0.get());
        let r = f();
        self.0.set(heartbeats());
        r
    }
}

impl Drop for OffTheCount {
    fn drop(&mut self) {
        set_heartbeats(self.0.get());
    }
}
