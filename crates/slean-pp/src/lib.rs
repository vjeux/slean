//! Lean's delaborator and pretty printer (`src/Lean/PrettyPrinter`), ported to Rust over
//! lean-abi's views (PORT-DESIGN.md; owner: runtime). One Rust file per Lean file.

#![forbid(unsafe_code)]

pub mod delab_analyze;
pub mod delab_basic;
pub mod delab_builtins;
pub mod delab_consts;
pub mod delab_field_notation;
pub mod delab_mvar;
pub mod delab_options;
pub mod entries;
#[path = "gen/exports.rs"]
pub mod exports;

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived.rs"]
pub mod derived;
pub mod for_kind;
pub mod formatter;
pub mod interp_descr;
pub mod paren_entries;
pub mod parenthesizer;
pub mod parser_compiler;
pub mod pp_hand;
pub mod pretty_printer;
