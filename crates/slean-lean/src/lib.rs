//! Lean's own `Lean.*` modules ported to Rust (spec 002 FR32, DEC-17): one crate with a module
//! per area, as Lean's source tree is one package. Each module names the Lean files it ports.

#![forbid(unsafe_code)]

// Generated code names the crate from outside and inside alike.
extern crate self as slean_lean;

pub mod compiler;
pub mod compiler_ir;
pub mod core;
pub mod data;
pub mod doc;
pub mod elab;
pub mod elab_decl;
pub mod env;
pub mod grammar;
pub mod grind;
pub mod meta;
pub mod meta_match;
pub mod parser;
pub mod pp;
pub mod reuse;
pub mod server;
pub mod simp;
pub mod sym;
pub mod tactic;
pub mod tactic_do;
pub mod tactic_meta;

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived/mod.rs"]
pub mod derived;
#[path = "gen/exports.rs"]
pub mod exports;
#[path = "gen/constants.rs"]
pub mod gen_constants;
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
