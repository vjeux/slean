//! Lean's language server (`src/Lean/Server`, `src/Lean/Widget`), ported to Rust on lean-obj's
//! safe API (PORT-DESIGN.md; SAFETY.md tier 3; owner: server). One Rust file per Lean file, one
//! function per definition. Their C entries are generated `lean_obj::export!` invocations
//! (`gen/exports.rs`, from `ports.txt`); `cargo xtask slean` links the originals under
//! `slean_lean_<symbol>` for `SLEAN_RUST` and `SLEAN_RUST_CHECK`.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived.rs"]
pub mod derived;

pub mod compiler;
pub mod library_suggestions;
pub mod server;
/// Proof-state snapshot RPC for AI tactic search (spec 032; perf-snapshot track).
pub mod snapshot_rpc;
pub mod support;
pub mod widget;

pub mod derive_rpc_generic;
pub mod derive_rpc_rt;
/// The ported modules' generated C entries (`cargo xtask abi-gen --exports` from `ports.txt`):
/// `lean_obj::export!` invocations only (spec 016 FR12).
#[path = "gen/exports.rs"]
pub mod exports;
pub mod library_suggestions_startup;
pub mod options_startup;
pub mod server_startup;
pub mod watchdog_elims;

/// Every entry point of the ported modules, referenced from the binary so the linker keeps them:
/// the interpreter finds them by name.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[path = "gen/constants.rs"]
pub mod gen_constants;
