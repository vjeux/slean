//! Lean's `leanexport` tool in Rust: ports of lean4 `src/LeanExport.lean`,
//! `src/LeanExport/Basic.lean` (the lean4export NDJSON writer) and `src/LeanExport/Parse.lean`
//! (its reader), v4.36.0 (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0), swapped in for the
//! compiled modules of `libLeanExport.a`. `slean-olean`'s `export` module writes the same format
//! from `.olean` files directly.

#![forbid(unsafe_code)]
#![allow(non_upper_case_globals)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-leanexport.rs";);

slean_version::if_ge_4_35! {
    pub mod basic;
    pub mod constant;
    pub mod driver;
    pub mod env;
    pub mod parse;
    mod visited;
}
// Lean v4.33 and v4.34 have no `LeanExport`: the functions callers use say so (spec 036 FR4).
slean_version::if_lt_4_35! {
    mod absent;
    pub use absent::{driver, env, parse};
}

/// The swapped symbols, referenced from the `leanexport` binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-leanexport.rs";);
