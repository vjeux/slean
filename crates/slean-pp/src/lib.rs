//! Lean's delaborator and pretty printer (`src/Lean/PrettyPrinter`), ported to Rust over
//! lean-types' views (PORT-DESIGN.md; owner: runtime). One Rust file per Lean file.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-pp.rs";);

pub mod decl_with_sig_pp;
pub mod delab_analyze;
pub mod delab_basic;
pub mod delab_basic_startup;
pub mod delab_builtins;
pub mod delab_consts;
pub mod delab_field_notation;
pub mod delab_memo;
pub mod delab_mvar;
pub mod delab_options;
pub mod delab_options_startup;
pub mod direct;
pub mod entries;
#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-pp.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-pp.rs";);
pub mod for_kind;
pub mod formatter;
pub mod gen_init_parser;
pub mod interp_descr;
pub mod one_line;
pub mod options_startup;
pub mod paren_entries;
pub mod parenthesizer;
pub mod parser_compiler;
pub mod pp_attr_startup;
pub mod pp_fns_startup;
pub mod pp_hand;
pub mod pp_startup;
pub mod pretty_printer;
pub mod selftest;
pub mod sub_expr_generic;
pub mod unresolve;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-pp.rs";);
