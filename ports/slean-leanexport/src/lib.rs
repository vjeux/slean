//! Lean's `leanexport` tool in Rust: ports of lean4 `src/LeanExport.lean` and
//! `src/LeanExport/Basic.lean` (the lean4export NDJSON writer), v4.36.0 (Copyright (c) 2025 Lean
//! FRO, LLC, Apache 2.0), swapped in for the compiled modules of `libLeanExport.a`.
//! `slean-olean`'s `export` module writes the same format from `.olean` files directly. An export
//! is read by slean-olean's parallel reader (`leanchecker --from-export`, and `lake check`'s
//! constants as Lean's objects: slean-kernel-lean's `exported_env`), not by a port of
//! `src/LeanExport/Parse.lean`, whose functions stay compiled Lean (`LeanExport.Parse`'s
//! structure and its instances below).

#![forbid(unsafe_code)]
#![allow(non_upper_case_globals)]

// spec 004 FR54: the unit tests link Lean's CaDiCaL bindings, which slean-lean calls.
#[cfg(test)]
use slean_cadical as _;
#[cfg(test)]
use slean_lean_capi as _;

pub mod basic;
pub mod constant;
pub mod driver;
pub mod env;
mod visited;

/// The swapped symbols, referenced from the `leanexport` binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    module_init::entry_points()
}

pub mod module_init;

// spec 016: the lines of this crate's port list that name no function of its own.
lean_obj::lean_ports! {
    module "LeanExport.Json";
    derived ::lean_types::lean_export::parse::{"LeanExport.ExportedEnv"} in "LeanExport.Parse";
}
