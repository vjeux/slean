//! Lean's declaration elaborators, ported to safe Rust over lean-types and lean-obj
//! (PORT-DESIGN.md, SAFETY.md tier 3; owner: elab-decl): `structure` and `inductive` commands and
//! their mutual-inductive framework (`src/Lean/Elab/Structure.lean`, `Inductive.lean`,
//! `MutualInductive.lean`), computed fields (`ComputedFields.lean`) and pattern variables
//! (`PatternVar.lean`). One Rust file per Lean file, one function per definition, same names and
//! order. Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`. Definitions that build syntax with quotations
//! and derived instances stay compiled; monad-generic helpers run on their callers' dictionaries.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-elab-decl.rs";);

pub mod coinductive;
pub mod compat_entries;
pub mod computed_fields;
pub mod idbg;
pub mod inductive;
pub mod mutual_inductive;
pub mod pattern_var;
pub mod selftest;
pub mod structure;
#[allow(dead_code)]
pub(crate) mod term;
#[allow(dead_code)]
pub(crate) mod util;
pub mod util_commands;

pub mod attr_startup;
#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-elab-decl.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-elab-decl.rs";);
pub mod options_startup;
pub mod trace_startup;

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = exports::entry_points();
    v.extend(selftest::probes());
    v
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-elab-decl.rs";);
