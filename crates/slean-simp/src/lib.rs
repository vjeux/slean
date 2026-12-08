//! Lean's `simp` (`src/Lean/Meta/Tactic/Simp`) and `bv_decide`'s frontend, ported to Rust over
//! lean-abi's views (PORT-DESIGN.md; owner: elaborator core). One Rust file per Lean file, one
//! function per definition, same names and order.

#![forbid(unsafe_code)]
