//! Lake-compatible builds as a resident server: memoized queries keyed by their
//! inputs and by what they read, a shared proof cache, and statements-first
//! scheduling across cores and machines. The design is in INCREMENTAL.md.
//!
//! Today: file-level builds (`slean build`) that run the reference `lean` per module with
//! Lake's exact traces, so that Lake and slean agree on what is up to date.

pub mod aot;
pub mod cli;
pub mod dag;
pub mod lake;
pub use slean_record as record;
