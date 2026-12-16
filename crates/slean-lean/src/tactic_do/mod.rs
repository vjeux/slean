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

// spec 036: every port is held on <= v4.35 and >= v4.37 (ports-compat.txt), the compiled originals
// run there; the modules below are built on v4.36 only.
slean_version::if_ge_4_36! {
    slean_version::if_lt_4_37! {
        pub mod compat_entries;
        pub mod do_;
        pub mod vc_gen;
        pub mod attr_startup;
        pub mod options_startup;
        pub mod trace_startup;
    }
}
/// Name and constant helpers (`tactic_do_name!`, `cexpr!`): exported macros, so not behind a version macro.
pub mod util;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    crate::exports::entry_points()
}
