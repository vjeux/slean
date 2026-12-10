//! Lean's declaration elaborators, ported to safe Rust over lean-types and lean-obj
//! (PORT-DESIGN.md, SAFETY.md tier 3; owner: elab-decl): `structure` and `inductive` commands and
//! their mutual-inductive framework (`src/Lean/Elab/Structure.lean`, `Inductive.lean`,
//! `MutualInductive.lean`), computed fields (`ComputedFields.lean`) and pattern variables
//! (`PatternVar.lean`). One Rust file per Lean file, one function per definition, same names and
//! order. Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`. Definitions that build syntax with quotations,
//! derived instances and monad-generic helpers stay compiled.

#![forbid(unsafe_code)]

pub mod coinductive;
pub mod computed_fields;
pub mod idbg;
pub mod inductive;
pub mod mutual_inductive;
pub mod pattern_var;
pub mod structure;
#[allow(dead_code)]
pub(crate) mod term;
#[allow(dead_code)]
pub(crate) mod util;

#[path = "gen/exports.rs"]
pub mod exports;

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived.rs"]
pub mod derived;

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}
