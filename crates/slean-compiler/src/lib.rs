//! Lean's compiler (`src/Lean/Compiler`: LCNF, IR, code generation), ported to Rust on lean-obj's
//! safe API and lean-types' views, with byte-identical output (PORT-DESIGN.md, SAFETY.md tier 3;
//! owner: IR). One Rust file per Lean file. Ported declarations are listed in `ports.txt`;
//! `cargo xtask abi-gen --exports` generates their C entries in `gen/exports.rs` as
//! `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

pub mod lcnf {
    pub mod basic;
    pub mod phase_ext;
}

#[path = "gen/exports.rs"]
pub mod exports;
