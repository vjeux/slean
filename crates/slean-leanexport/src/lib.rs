//! Lean's `leanexport` tool in Rust: ports of lean4 `src/LeanExport.lean`,
//! `src/LeanExport/Basic.lean` (the lean4export NDJSON writer) and `src/LeanExport/Parse.lean`
//! (its reader), v4.36.0 (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0), swapped in for the
//! compiled modules of `libLeanExport.a`. `slean-olean`'s `export` module writes the same format
//! from `.olean` files directly.

#![forbid(unsafe_code)]
#![allow(non_upper_case_globals)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived/mod.rs"]
pub mod derived;

pub mod basic;
pub mod constant;
pub mod driver;
pub mod env;
pub mod parse;
mod visited;

/// The swapped symbols, referenced from the `leanexport` binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[path = "gen/exports.rs"]
pub mod exports;

// spec 016 FR67: the lines of this crate's port list that name no function of its own.
lean_obj::lean_ports! {
    derived ::lean_types::lean_export::parse::{"LeanExport.ExportedEnv"} in "LeanExport.Parse";
}
