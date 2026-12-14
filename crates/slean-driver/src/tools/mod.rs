//! The `main`s of the toolchain's tools that the multi-call `lean` runs when started under their
//! names (spec 004 FR26): Lean's Lake, `leanexport` and `leanchecker`, each over its library.

pub mod lake;
pub mod leanchecker;
pub mod leanexport;
