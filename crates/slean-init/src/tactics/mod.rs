//! `Init.Tactics`, `Init.Omega.*`, `Init.Grind.*`, `Init.Simproc*` and `Std.Tactic.Do.*`: the Init
//! and Std code the tactics run (tactics lane; spec 002 FR29). One file per Lean module at its
//! lean-calls path (`init/omega/linear_combo.rs`), its declarations in `ports.txt`'s `tactics`
//! section.

pub mod init;
pub mod lean_std;
