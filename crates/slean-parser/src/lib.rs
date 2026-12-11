//! Rust port of Lean v4.36.0's parser (`src/Lean/Parser`) on lean-obj's safe API (SAFETY.md tier
//! 3): Lean.Parser.Types and Lean.Parser.Basic in `safe`, exported through abi-gen's glue
//! (`gen/exports.rs`, from this crate's `ports.txt`, spec 016). Parser state and tables keep Lean's
//! layout (user parsers read and write them), and the closures are the ones compiled Lean builds,
//! so the `Syntax` they produce is identical.
#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived.rs"]
pub mod derived;

#[path = "gen/exports.rs"]
pub mod exports;
pub mod gen_pp_doc_parser;
pub mod options_startup;
pub mod safe;

/// Every entry point of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[path = "gen/constants.rs"]
pub mod gen_constants;
