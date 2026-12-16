//! Lean's linters (`src/Lean/Linter`), ported to Rust over lean-types' views (PORT-DESIGN.md;
//! owner: runtime). One Rust file per Lean file.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-linter.rs";);
pub mod init_globals;
pub mod linter_startup;

pub mod ambiguous_open;
pub mod basic;
pub mod builtin;
pub mod check_univs;
slean_version::if_ge_4_35! {
    pub mod code_quality_frontend;
}
pub mod coe;
pub mod compiler_ir_startup;
pub mod constants;
pub mod constructor_as_variable;
pub mod def_prop;
pub mod deprecated;
pub mod deprecated_attr_lams;
pub mod deprecated_startup;
pub mod docs_on_alt;
pub mod dup_namespace;
pub mod entries;
pub mod env_linter_frontend;
#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-linter.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-linter.rs";);
pub mod extra_startup;
pub mod global_attribute_in;
pub mod info_summary;
pub mod info_util;
pub mod init;
pub mod init_startup;
pub mod internal_module;
pub mod linter_init;
pub mod list;
pub mod missing_docs;
pub mod omit;
pub mod options_startup;
pub mod persistent_lint_log;
pub mod rt_helpers;
pub mod sets;
pub mod tactic_type_check;
pub mod unnecessary_seq_focus;
pub mod unreachable_tactic;
pub mod unused_decidable_in_type;
pub mod unused_simp_args;
pub mod unused_variables;
pub mod unused_variables_startup;
pub mod util;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-linter.rs";);
