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
#[path = "gen/derived/mod.rs"]
pub mod derived;

pub mod coinductive;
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
#[path = "gen/exports.rs"]
pub mod exports;
pub mod options_startup;
pub mod trace_startup;

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = exports::entry_points();
    v.extend(selftest::probes());
    v
}

#[path = "gen/constants.rs"]
pub mod gen_constants;
