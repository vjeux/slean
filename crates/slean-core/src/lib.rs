//! The monad runtime every port builds on ([`rt`], spec 021), Lean's small core modules
//! (`src/Lean/*.lean` outside Meta, Elab and the environment: `Lean.PrivateName`, `Lean.Runtime`,
//! `Lean.HeadIndex`, ...), and the entry points of the differential tests that run Rust twins
//! (lean-containers', lean-calls' and export!'s) next to Lean's compiled code ([`selftest`],
//! [`abi_selftest`]).
//!
//! The core modules are ported to safe Rust over lean-types (PORT-DESIGN.md, SAFETY.md tier 3;
//! owner: frontend): one Rust file per Lean file, one function per definition, same names and
//! order. Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`. (They were the slean-lean-core crate until
//! Dec 13, PLAN Phase 1 #5.)

#![forbid(unsafe_code)]

pub mod abi_selftest;
pub mod config_elab;
pub mod selftest;

// The monad runtime every port builds on (elaborator core; SAFETY.md, spec 021): see [`rt`].
pub mod rt;

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-core.rs";);

pub mod aux_recursor;
pub mod ext_calls;
pub mod head_index;
pub mod modifiers;
pub mod original_const_kind;
pub mod private_name;
pub mod proj_fns;
pub mod runtime;
pub mod startup;
pub mod to_level;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-core.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-core.rs";);

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-core.rs";);
