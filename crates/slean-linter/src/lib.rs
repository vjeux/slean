//! Lean's linters (`src/Lean/Linter`), ported to Rust over lean-abi's views (PORT-DESIGN.md;
//! owner: runtime). One Rust file per Lean file.

#![forbid(unsafe_code)]

pub mod basic;
pub mod builtin;
pub mod check_univs;
pub mod coe;
pub mod constants;
pub mod constructor_as_variable;
pub mod def_prop;
pub mod deprecated;
pub mod docs_on_alt;
pub mod dup_namespace;
pub mod entries;
pub mod env_linter_frontend;
#[path = "gen/exports.rs"]
pub mod exports;

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived.rs"]
pub mod derived;
pub mod global_attribute_in;
pub mod info_util;
pub mod init;
pub mod internal_module;
pub mod list;
pub mod missing_docs;
pub mod omit;
pub mod persistent_lint_log;
pub mod unnecessary_seq_focus;
pub mod unreachable_tactic;
pub mod unused_decidable_in_type;
pub mod unused_simp_args;
pub mod unused_variables;
pub mod util;
