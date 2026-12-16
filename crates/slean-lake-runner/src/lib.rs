//! slean's runner of `lakefile.lean` workspaces (spec 031 FR14, FR25; the coordinator's Step 2B).
//!
//! A workspace with a `lakefile.lean` (at its root or in a dependency) is loaded by Lake's own
//! loader, which elaborates the configuration; slean-build then plans and builds it natively from
//! the description written here. Everything this crate needs from Lake goes through Lake's
//! exported functions (`lean_obj::import!`), never a Rust port's internals: the same code runs
//! whether Lake's code is slean-lake's ports or Lake's own, compiled from its IR (spec 002 FR30),
//! which lets slean-lake go.

#![forbid(unsafe_code)]

pub mod describe;
pub mod entry;
pub mod offer;
pub mod probe;
