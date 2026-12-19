//! What a process knows of its native module initializers (spec 044 FR18): a generation that
//! moves whenever one may have appeared, a library loaded (slean-ir's `load_library`, Lean's
//! `Dynlib.load`) or a module initializer registered, for the facts kept about modules found
//! without one (slean-lean's `run_init_attr_for_mod`).

use std::sync::atomic::{AtomicU64, Ordering};

static GENERATION: AtomicU64 = AtomicU64::new(0);

/// How many times a library was loaded or a module initializer registered in this process.
pub fn initializers_generation() -> u64 {
    GENERATION.load(Ordering::Acquire)
}

/// A library was loaded, or a module initializer registered: a module found without a native
/// initializer may have one now.
pub fn note_initializers_changed() {
    GENERATION.fetch_add(1, Ordering::AcqRel);
}
