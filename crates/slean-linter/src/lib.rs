//! Lean's linters (`src/Lean/Linter`), ported to Rust over lean-abi's views (PORT-DESIGN.md;
//! owner: runtime). One Rust file per Lean file.

#![forbid(unsafe_code)]

pub mod deprecated;
pub mod entries;
#[path = "gen/exports.rs"]
pub mod exports;
pub mod init;
pub mod missing_docs;
pub mod unused_variables;
