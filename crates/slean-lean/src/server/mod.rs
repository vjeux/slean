//! Lean's language server (`src/Lean/Server`, `src/Lean/Widget`), ported to Rust on lean-obj's
//! safe API (PORT-DESIGN.md; SAFETY.md tier 3; owner: server). One Rust file per Lean file, one
//! function per definition. Their C entries are generated `lean_obj::export!` invocations
//! (`gen/exports.rs`, from `ports.txt`); `cargo xtask slean` links the originals under
//! `slean_lean_<symbol>` (the older Lean versions' own code, spec 036 FR4).

#![forbid(unsafe_code)]

pub mod compat_entries;
pub mod compiler;
slean_version::if_ge_4_35! {
    // v4.33 and v4.34 run their own compiled library suggestions (ports-compat.txt).
    pub mod library_suggestions;
}
pub mod server;
/// Proof-state snapshot RPC for AI tactic search (spec 032; perf-snapshot track).
pub mod snapshot_rpc;
pub mod support;
pub mod widget;

pub mod derive_rpc_generic;
pub mod derive_rpc_rt;
pub mod library_suggestions_startup;
pub mod options_startup;
pub mod server_startup;

/// Every entry point of the ported modules, referenced from the binary so the linker keeps them:
/// the interpreter finds them by name.
pub fn entry_points() -> Vec<*const ()> {
    crate::exports::entry_points()
}
