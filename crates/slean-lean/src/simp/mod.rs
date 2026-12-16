//! Lean's `simp` (`src/Lean/Meta/Tactic/Simp`), ported to Rust over lean-types and lean-obj
//! (PORT-DESIGN.md, SAFETY.md; owner: elaborator core). One Rust file per Lean file, one function
//! per definition, same names and order.

#![forbid(unsafe_code)]
// src/main.rs is the port of Simp/Main.lean (one Rust file per Lean file).
#![allow(special_module_name)]

pub mod arith;
pub mod attr;
pub mod builtin_simprocs;
pub mod diagnostics;
pub mod dsimp;
pub mod have_telescope;
pub mod inst_globals;
pub mod loop_protection;
pub mod main;
pub mod meta_startup;
pub mod rewrite;
pub mod runtime;
pub mod simp_all;
pub mod simp_congr_theorems;
pub mod simp_reject;
pub mod simp_theorems;
pub mod simp_theorems_startup;
pub mod simproc;
pub mod specializations;
pub mod types;

pub mod options_startup;
pub mod simp_trace_startup;

/// Every C symbol slean-simp exports, for binaries to reference so the linker keeps them (Lean's
/// compiled code, which calls them, comes later on the link line).
pub fn entry_points() -> Vec<*const ()> {
    crate::exports::entry_points()
}
