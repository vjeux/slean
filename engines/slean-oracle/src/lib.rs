//! The slean oracle: runs the reference Lean (v4.37.0) and slean on a corpus and compares
//! kernel verdicts, messages and per-declaration exports, so that every compatibility claim
//! can be checked with one command, `cargo xtask oracle <corpus>`.
//!
//! - [`corpora`]: what can be checked (Lean's test suite, the Lean Kernel Arena, …);
//! - [`corpus`]: items and how each kind is checked;
//! - [`slean`]: the commands of the `slean` binary the oracle relies on;
//! - [`export`]: an independent reader of lean4export files and a per-declaration diff;
//! - [`run`] and [`report`]: running a corpus on all cores and reporting.
//!
//! Results are cached by the hash of everything they depend on (the reference toolchain or
//! the slean binary, and every input file), so a rerun only checks what changed.

#![forbid(unsafe_code)]

pub mod asked;
pub mod builds;
pub mod c_equiv;
pub mod cache;
pub mod calls;
pub mod corpora;
pub mod corpus;
pub mod deferred;
pub mod depths;
pub mod diff_shim;
pub mod differences;
pub mod edits;
pub mod export;
pub mod fetch;
pub mod hash;
pub mod ir_equiv;
pub mod late;
pub mod library;
pub mod lister;
pub mod machine;
pub mod modules;
pub mod normalize;
pub mod olean_store;
pub mod options;
pub mod perf;
pub mod pool;
pub mod process;
pub mod rebuilds;
pub mod report;
pub mod room;
pub mod run;
pub mod slean;
pub mod toolchain;
pub mod tools;
pub mod tree;
pub mod turns;
pub mod workers;
mod written;
