//! Lean's compiler (`src/Lean/Compiler`: LCNF, IR, code generation), ported to Rust over
//! lean-abi's views with byte-identical output (PORT-DESIGN.md; owner: IR). One Rust file per
//! Lean file. Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`.

pub mod lcnf {
    pub mod basic;
}

#[path = "gen/exports.rs"]
pub mod exports;
