//! The regions a program frees (`CompactedRegion.free`, through `Environment.freeRegions` or called
//! directly), and the caches that keep Lean objects past the call that made them (spec 003 FR17).
//!
//! `freeRegions` requires the environment it frees to be the last reference to anything derived from
//! its imports. A cache of slean's (a memo of lookups, a resolver's facts) is one more reference,
//! which the program knows nothing of. A freed region's bytes stay where they are, so what such a
//! cache holds stays readable, and no other object is ever at its address. But the program may now
//! write over the file, or empty it, and the bytes are the file's: a release then reads what the
//! file holds by then as a reference count, or a page that is gone. A cache keeps its objects in a
//! [`Kept`], or is a [`slean_base::session_cache`]: either forgets them (leaks them, never touching
//! them again) when regions were freed since they were kept.

pub use slean_base::regions::{Kept, generation};

/// The kernel's part of a free ([`at_free`]).
static AT_FREE: slean_base::sync::OnceLock<fn()> = slean_base::sync::OnceLock::new();

/// `release` runs from now on at each free of a region, on the thread that frees it (set once, by
/// slean-kernel-lean): it releases the pools the kernel keeps its decoded constants in.
pub fn at_free(release: fn()) {
    let _ = AT_FREE.set(release);
}

/// A program frees a region (slean-olean-abi's `CompactedRegion.free`), whose bytes are still the
/// ones read: what the kernel and this thread keep past the call that made it is released first,
/// what other threads keep is forgotten from now on ([`Kept`], [`slean_base::session_cache`]).
pub fn note_freed() {
    if let Some(release) = AT_FREE.get() {
        release();
    }
    slean_rt_core::task::run_idle_hooks();
    lean_obj::later::before_a_free();
    slean_base::session_cache::start_over();
    slean_base::regions::count_freed();
}
