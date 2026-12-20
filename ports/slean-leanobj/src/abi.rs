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

thread_local! {
    /// The heartbeats [`replay_heartbeats`] charged on this thread.
    static REPLAYED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// spec 001 FR5: charges again the `n` heartbeats a memo recorded for a call it answers without
/// running it, counted apart so that what a memo records ([`HeartbeatMark::run_count`]) leaves
/// them out: replayed counts recorded again compound wherever recorded calls share work.
pub fn replay_heartbeats(n: u64) {
    add_heartbeats(n);
    REPLAYED.with(|r| r.set(r.get().wrapping_add(n)));
}

/// The heartbeats [`replay_heartbeats`] charged on this thread so far.
pub fn replayed_heartbeats() -> u64 {
    REPLAYED.with(std::cell::Cell::get)
}

/// spec 001 FR5: the heartbeat counts at a point, from which a memo records what a run of the call
/// it answers counts.
#[derive(Clone, Copy)]
pub struct HeartbeatMark {
    beats: u64,
    replayed: u64,
}

impl HeartbeatMark {
    /// The counts now.
    pub fn now() -> Self {
        HeartbeatMark {
            beats: heartbeats(),
            replayed: replayed_heartbeats(),
        }
    }

    /// The heartbeats counted since the mark that a run of the call counts: all but the memos'
    /// replays.
    pub fn run_count(self) -> u64 {
        let replayed = replayed_heartbeats().wrapping_sub(self.replayed);
        heartbeats()
            .saturating_sub(self.beats)
            .saturating_sub(replayed)
    }
}
