//! Lean's match compiler and the auxiliary constructions of inductive types, ported to Rust
//! over lean-types and lean-obj (PORT-DESIGN.md, SAFETY.md tier 3; owner: meta-match):
//! `Lean.Meta.Match.*`, `Lean.Meta.Constructions.*`, `Lean.Meta.IndPredBelow` and
//! `Lean.Meta.SizeOf`. One Rust file per Lean file, one function per definition, same names and
//! order. Module paths mirror Lean's below `Lean.Meta`: the port of `Lean.Meta.Match.Basic` is
//! [`match_::basic`]. Ported declarations are listed in `ports.txt` (`# pending` until their
//! batch's landing gate); `cargo xtask abi-gen --exports` generates their C entries in
//! `gen/exports.rs` as `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-meta-match.rs";);

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-meta-match.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-meta-match.rs";);
pub mod meta_startup;

pub mod constructions;
pub mod ind_pred_below;
pub mod match_;
pub mod match_startup;
pub mod names;
pub mod options_startup;
pub mod shell;
pub mod size_of;
pub mod util;
slean_version::if_ge_4_36! {
    pub mod with_ptr_eq;
}

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-meta-match.rs";);
