//! slean's runner of `lakefile.lean` workspaces (spec 031 FR14, FR25, FR35; the coordinator's
//! Step 2B).
//!
//! A workspace with a `lakefile.lean` (at its root or in a dependency) is loaded in the `lake`
//! process by Lake's own loader, which elaborates the configuration with slean's frontend (the
//! user's `lakefile.lean` is user code importing Lake); slean-build then plans and builds it
//! natively from the description made here, or Lake's own code runs the command on the workspace
//! it loaded. Everything this crate needs from Lake goes through Lake's exported functions
//! (`lean_obj::import!`), which slean-lake's Rust ports serve (spec 006 DEC-7: no Lake `.ir` in
//! slean's binaries).

#![forbid(unsafe_code)]

pub mod describe;
pub mod entry;
pub mod probe;
