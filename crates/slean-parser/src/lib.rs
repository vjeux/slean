//! Rust port of Lean v4.36.0's parser (`src/Lean/Parser`), its compiler of formatters and
//! parenthesizers (`src/Lean/ParserCompiler`), the pretty printer's parser-driven half and the
//! linters, one Rust module per Lean module (PORT-DESIGN.md). Parser state and tables keep Lean's
//! layout (user parsers read and write them); the combinators are ported one by one so that the
//! `Syntax` they produce is identical.
#![allow(clippy::missing_safety_doc, non_upper_case_globals, non_snake_case)]

pub mod ext;
pub mod hashmap;
pub mod parser;
pub mod safe;

/// Every entry point of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    parser::entry_points()
}
