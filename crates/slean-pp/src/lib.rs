//! Lean's delaborator and pretty printer (`src/Lean/PrettyPrinter`), ported to Rust over
//! lean-types' views (PORT-DESIGN.md; owner: runtime). One Rust file per Lean file.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived/mod.rs"]
pub mod derived;

pub mod core_dicts;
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
#[path = "gen/exports.rs"]
pub mod exports;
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

#[path = "gen/constants.rs"]
pub mod gen_constants;
