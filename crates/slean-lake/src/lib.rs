//! Ports of Lake's modules (`src/lake/Lake`), one Rust module per Lean module, for slean's
//! `lake` (LAKE.md), on lean-obj's safe API (SAFETY.md tier 3). Their C entries are generated
//! `lean_obj::export!` invocations (`gen/exports.rs`, from `ports.txt`); `cargo xtask slean` links
//! the originals under `slean_lean_<symbol>` for `SLEAN_RUST` and `SLEAN_RUST_CHECK`.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived/mod.rs"]
pub mod derived;

pub mod build;
pub mod check;
pub mod cli;
pub mod config;
pub mod dsl;
pub mod lake_main;
pub mod load;
pub mod reservoir;
pub mod toml;
pub mod util;
pub mod version;

/// The ported modules' generated C entries (`cargo xtask abi-gen --exports` from `ports.txt`):
/// `lean_obj::export!` invocations only (spec 016 FR12).
#[path = "gen/exports.rs"]
pub mod exports;

/// Every entry point of the ported modules, referenced from `lake` so the linker keeps them:
/// the interpreter finds them by name.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[path = "gen/constants.rs"]
pub mod gen_constants;

#[path = "gen/encoders.rs"]
pub mod gen_encoders;

#[path = "gen/decoders.rs"]
pub mod gen_decoders;
