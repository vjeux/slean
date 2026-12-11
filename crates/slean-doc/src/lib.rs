//! Lean's docstring elaboration (`src/Lean/Elab/DocString.lean` and its `Builtin` modules) and the
//! docstring queries of `src/Lean/DocString.lean` (with `Add`, `Types` and `DeferredCheck`),
//! ported to Rust on the safe API (SAFETY.md tier 3; docstring track). One Rust file per Lean
//! file, one function per definition, under the same names (spec 002 FR1).

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived.rs"]
pub mod derived;

pub mod doc_string;
pub mod elab;
#[path = "gen/exports.rs"]
pub mod exports;
pub mod log;
pub mod options_startup;
pub mod startup;
pub mod startup_attrs;
pub use slean_elab::term_dicts;

#[path = "gen/constants.rs"]
pub mod gen_constants;
