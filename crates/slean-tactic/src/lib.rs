//! Lean's tactic framework and built-in tactics (`src/Lean/Elab/Tactic`, `src/Lean/Meta/Tactic`
//! minus Simp and Grind), ported to Rust over lean-abi's views (PORT-DESIGN.md; owner: tactics).
//! One Rust file per Lean file, one function per definition, same names and order.

pub mod runtime;
