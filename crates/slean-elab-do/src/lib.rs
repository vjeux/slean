//! Lean's `do`-notation elaborator (`src/Lean/Elab/Do`, `src/Lean/Elab/BuiltinDo`), ported to
//! safe Rust over lean-types (PORT-DESIGN.md, SAFETY.md tier 3; owner: elab-do). One Rust file
//! per Lean file, one function per definition, same names and order. Ported declarations are
//! listed in `ports.txt`; `cargo xtask abi-gen --exports` generates their C entries in
//! `gen/exports.rs`.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-elab-do.rs";);

// spec 036 FR4: v4.33/v4.34 run their compiled `do` elaborator whole (abi-gen exports none of
// this crate's ports there: v4.35 reworked it), so the ported modules are only built from v4.35.
slean_version::if_ge_4_35! {
pub mod dm;
pub mod quote;
pub mod do_ {
    pub mod basic;
    pub mod control;
    pub mod forward_syntax;
    pub mod infer_control_info;
    pub mod legacy;
    pub mod pattern_var;
    pub mod switch;
}
pub mod builtin_do {
    pub mod basic;
    #[path = "for_.rs"]
    pub mod r#for;
    pub mod forward;
    #[path = "if_.rs"]
    pub mod r#if;
    pub mod jump;
    #[path = "let_.rs"]
    pub mod r#let;
    #[path = "match_.rs"]
    pub mod r#match;
    pub mod match_expr;
    pub mod misc;
    pub mod repeat;
    pub mod try_catch;
}
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-elab-do.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-elab-do.rs";);

slean_version::if_ge_4_35! {
pub mod options_startup;
pub mod trace_startup;
}

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-elab-do.rs";);
