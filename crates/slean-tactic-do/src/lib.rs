//! `Lean.Elab.Tactic.Do` and `Lean.Elab.Tactic.VCGen` (`src/Lean/Elab/Tactic/Do`,
//! `src/Lean/Elab/Tactic/VCGen`): the `mvcgen`/`vcgen` tactics, the `SPred` proof mode and their
//! `Std.Do` support, ported to Rust over lean-types and lean-obj (PORT-DESIGN.md, SAFETY.md tier
//! 3; owner: tactic-do). One Rust file per Lean file, one function per definition, same names and
//! order. Module paths mirror Lean's below `Lean.Elab.Tactic`: the port of
//! `Lean.Elab.Tactic.Do.ProofMode.MGoal` is [`do_::proof_mode::m_goal`]. Ported declarations are
//! listed in `ports.txt` (`# pending` until their batch's landing gate); `cargo xtask abi-gen
//! --exports` generates their C entries in `gen/exports.rs` as `lean_obj::export!` invocations.

#![forbid(unsafe_code)]
#![allow(non_upper_case_globals)]
#![allow(mixed_script_confusables, confusable_idents, uncommon_codepoints)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-tactic-do.rs";);

// spec 036: every port is held on <= v4.34 and >= v4.37 (ports-compat.txt), the compiled originals
// run there; on v4.35 only the ports whose source v4.35 changed are held (port-drift); the modules
// below are built on v4.35 and v4.36.
slean_version::if_ge_4_35! {
    slean_version::if_lt_4_37! {
        pub mod compat_entries;
        pub mod do_;
        pub mod vc_gen;
        pub mod attr_startup;
        pub mod options_startup;
        pub mod trace_startup;
    }
}
/// Name and constant helpers (`name!`, `cexpr!`): exported macros, so not behind a version macro.
pub mod util;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-tactic-do.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-tactic-do.rs";);

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-tactic-do.rs";);
