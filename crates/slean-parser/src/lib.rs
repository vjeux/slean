//! Lean's parser (`src/Lean/Parser`, `src/Lean/ParserCompiler`), ported to Rust over lean-abi's
//! views (PORT-DESIGN.md; owner: runtime). One Rust file per Lean file, one function per
//! definition; the built-in grammars are generated data.
