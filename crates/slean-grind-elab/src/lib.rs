//! Rust ports of Lean v4.36.0's `grind` tactic front end (`src/Lean/Elab/Tactic/Grind`): the
//! `GrindTacticM` monad, the tactic evaluators, `grind` parameters and configuration, one Rust
//! module per Lean module, same names and order (PORTING.md; grind-elab track). Safe code on
//! lean-types' handles; the entries replacing compiled functions come from export!
//! (`ports.txt`), the rest of each module stays compiled.
#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-grind-elab.rs";);

// spec 036: every port is held on <= v4.35 and >= v4.37 (ports-compat.txt), the compiled originals
// run there; the modules below are built on v4.36 only.
slean_version::if_ge_4_36! {
slean_version::if_lt_4_37! {
pub mod anchor;
pub mod annotated;
pub mod basic;
pub mod builtin_tactic;
pub mod bv_decide;
pub mod cbv;
pub mod compat_entries;
pub mod config;
pub mod config_item;
pub mod d_simp;
pub mod d_simproc_dsl_builtin;
pub mod ext_startup;
pub mod filter;
pub mod grind_config_eval;
pub mod have;
pub mod let_to_have;
pub mod lift_let;
pub mod lint;
pub mod main_;
pub mod norm;
pub mod param;
pub mod quote;
pub mod register_sym_d_simp;
pub mod register_sym_simp;
pub mod rewrite;
pub mod runtime;
pub mod show_state;
pub mod simproc_dsl;
pub mod simproc_dsl_builtin;
pub mod sym;
pub mod trace;
pub mod with_grind_tactic_m;
}
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-grind-elab.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-grind-elab.rs";);

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-grind-elab.rs";);
