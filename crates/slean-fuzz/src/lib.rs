//! Adversarial inputs for slean's untrusted-input boundaries (spec 003 FR14, FR18): every file
//! format slean reads from disk and every message format it reads from a client, fed mutated
//! inputs that must each be accepted or refused with an error, never a panic, an abort or an
//! out-of-memory kill.
//!
//! - [`mutate`]: a deterministic generator and the edits that break binary formats.
//! - [`run`]: the harness: every seed, its truncations, then mutations, the same inputs on every
//!   run; a panic names the case and saves its input.
//! - [`targets`]: one function per boundary, from bytes to [`targets::Outcome`]. The suites of
//!   `tests/` run them under `cargo test`; `fuzz/`'s cargo-fuzz targets call the same functions.
//! - [`seeds`]: well-formed inputs to start from, written by slean's own writers from a Lean
//!   toolchain's files.
#![forbid(unsafe_code)]

pub mod mutate;
pub mod run;
pub mod seeds;
pub mod targets;
