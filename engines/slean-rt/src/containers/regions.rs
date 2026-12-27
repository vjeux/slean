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

pub use slean_base::regions::generation;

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
    slean_base::session_cache::start_over();
    slean_base::regions::count_freed();
}

/// A value holding Lean objects, kept past the call that made it: released as usual when dropped
/// or replaced, unless regions were freed since it was kept, in which case it is forgotten.
pub struct Kept<T> {
    generation: u64,
    value: Option<T>,
}

impl<T> Kept<T> {
    /// Nothing kept.
    pub const fn empty() -> Self {
        Kept {
            generation: 0,
            value: None,
        }
    }

    /// `value`, kept from now on.
    pub fn new(value: T) -> Self {
        Kept {
            generation: generation(),
            value: Some(value),
        }
    }

    /// Forgets the value if regions were freed since it was kept.
    fn forget_stale(&mut self) {
        if self.value.is_some() && self.generation != generation() {
            std::mem::forget(self.value.take());
        }
    }

    /// The value, unless none is kept or regions were freed since it was (it is forgotten then).
    pub fn get(&mut self) -> Option<&T> {
        self.forget_stale();
        self.value.as_ref()
    }

    /// The value, unless none is kept or regions were freed since it was (a stale value stays
    /// until replaced, taken or dropped, which forget it).
    pub fn current(&self) -> Option<&T> {
        self.value
            .as_ref()
            .filter(|_| self.generation == generation())
    }

    /// [`Kept::get`], mutably.
    pub fn get_mut(&mut self) -> Option<&mut T> {
        self.forget_stale();
        self.value.as_mut()
    }

    /// The value, `make`'s kept from now on when there is none or regions were freed since it was (it
    /// is forgotten then). Asked once: another thread may free one between two questions.
    #[inline]
    pub fn get_or_insert_with(&mut self, make: impl FnOnce() -> T) -> &mut T {
        self.forget_stale();
        if self.value.is_none() {
            // (as of before `make` ran: what it read may be freed meanwhile)
            self.generation = generation();
        }
        self.value.get_or_insert_with(make)
    }

    /// Keeps `value` instead, returning the previous one (still a [`Kept`]: dropping it releases
    /// or forgets it), so that the caller can drop it outside its borrows.
    pub fn replace(&mut self, value: T) -> Kept<T> {
        std::mem::replace(self, Kept::new(value))
    }

    /// Takes the value out: `None` if none is kept or regions were freed since it was (it is
    /// forgotten then). The caller releases what it takes as usual.
    pub fn take(&mut self) -> Option<T> {
        self.forget_stale();
        self.value.take()
    }
}

impl<T> Default for Kept<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> Drop for Kept<T> {
    fn drop(&mut self) {
        self.forget_stale();
    }
}
