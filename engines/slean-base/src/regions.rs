//! spec 003 FR17: how many module regions the process freed.

use std::sync::atomic::{AtomicU64, Ordering};

static FREED: AtomicU64 = AtomicU64::new(0);

/// How many times a region was freed in this process. What was kept of Lean's objects before it
/// moved may lie in a region whose file holds other bytes by now, or none: it is not read again.
pub fn generation() -> u64 {
    FREED.load(Ordering::Acquire)
}

/// Counts a region freed (slean-rt's `containers::regions::note_freed`).
pub fn count_freed() {
    FREED.fetch_add(1, Ordering::AcqRel);
}
