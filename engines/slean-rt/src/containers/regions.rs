//! The regions `Environment.freeRegions` unmaps (Lean/Environment.lean), and the caches that keep
//! Lean objects past the call that made them (spec 003 FR17).
//!
//! `freeRegions` requires the environment it frees to be the last reference to anything derived
//! from its imports, then unmaps their compacted regions. A per-thread cache (a memo of lookups, a
//! resolver's facts) breaks that precondition: what it keeps may lie in the unmapped memory, and a
//! release reads the object's reference count there, whether it comes from a replacement, a
//! clearing or the thread's exit. Such a cache keeps its objects in a [`Kept`], which forgets them
//! (leaks them, never touching them again) when regions were unmapped since they were kept.

use std::sync::atomic::{AtomicU64, Ordering};

static FREED: AtomicU64 = AtomicU64::new(0);

/// How many times `freeRegions` has started unmapping regions in this process.
pub fn generation() -> u64 {
    FREED.load(Ordering::Acquire)
}

/// Records that regions are about to be unmapped (slean-env's `freeRegions` calls it before
/// unmapping the first).
pub fn note_freed() {
    FREED.fetch_add(1, Ordering::AcqRel);
}

/// A value holding Lean objects, kept past the call that made it: released as usual when dropped
/// or replaced, unless regions were unmapped since it was kept, in which case it is forgotten.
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

    /// Forgets the value if regions were unmapped since it was kept.
    fn forget_stale(&mut self) {
        if self.value.is_some() && self.generation != generation() {
            std::mem::forget(self.value.take());
        }
    }

    /// The value, unless none is kept or regions were unmapped since it was (it is forgotten then).
    pub fn get(&mut self) -> Option<&T> {
        self.forget_stale();
        self.value.as_ref()
    }

    /// The value, unless none is kept or regions were unmapped since it was (a stale value stays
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

    /// Takes the value out: `None` if none is kept or regions were unmapped since it was (it is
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
