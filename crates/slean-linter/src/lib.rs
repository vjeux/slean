//! Lean's linters (`src/Lean/Linter`), ported to Rust over lean-abi's views (PORT-DESIGN.md;
//! owner: runtime). One Rust file per Lean file.

#![forbid(unsafe_code)]

pub mod init;
