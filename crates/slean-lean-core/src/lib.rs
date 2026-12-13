//! Lean's small core modules (`src/Lean/*.lean` outside Meta, Elab and the environment), ported
//! to safe Rust over lean-types (PORT-DESIGN.md, SAFETY.md tier 3; owner: frontend). One Rust
//! file per Lean file, one function per definition, same names and order. Ported declarations
//! are listed in `ports.txt`; `cargo xtask abi-gen --exports` generates their C entries in
//! `gen/exports.rs`.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived/mod.rs"]
pub mod derived;

pub mod aux_recursor;
pub mod head_index;
pub mod modifiers;
pub mod original_const_kind;
pub mod private_name;
pub mod proj_fns;
pub mod runtime;
pub mod startup;
pub mod to_level;

#[path = "gen/exports.rs"]
pub mod exports;

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[path = "gen/constants.rs"]
pub mod gen_constants;
