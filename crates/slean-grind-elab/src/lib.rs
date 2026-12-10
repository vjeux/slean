//! Rust ports of Lean v4.36.0's `grind` tactic front end (`src/Lean/Elab/Tactic/Grind`): the
//! `GrindTacticM` monad, the tactic evaluators, `grind` parameters and configuration, one Rust
//! module per Lean module, same names and order (PORTING.md; grind-elab track). Safe code on
//! lean-types' handles; the entries replacing compiled functions come from export!
//! (`ports.txt`), the rest of each module stays compiled.
#![forbid(unsafe_code)]

pub mod basic;
pub mod builtin_tactic;
pub mod runtime;

#[path = "gen/exports.rs"]
pub mod exports;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}
