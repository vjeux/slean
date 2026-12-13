//! Ports of Lake's modules (`src/lake/Lake`), one Rust module per Lean module, for slean's
//! `lake` (LAKE.md), on lean-obj's safe API (SAFETY.md tier 3). Their C entries are generated
//! `lean_obj::export!` invocations (`gen/exports.rs`, from `ports.txt`); `cargo xtask slean` links
//! the originals under `slean_lean_<symbol>` for `SLEAN_RUST` and `SLEAN_RUST_CHECK`.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-lake.rs";);

/// `lake`'s `main` (`LakeMain`): compiled `Lake.cli` run as Lean's generated C `main` runs it, on
/// every version.
pub mod lake_main;

// spec 036 FR4: every port is held on v4.37 (ports-compat.txt), whose reworked Lake runs compiled;
// the hand-written modules and the TOML codecs are left out of v4.37 builds.
slean_version::if_lt_4_37! {
    pub mod build;
    pub mod check;
    pub mod cli;
    pub mod compat_entries;
    pub mod config;
    pub mod dsl;
    pub mod load;
    pub mod reservoir;
    pub mod toml;
    pub mod util;
    pub mod version;
}

/// The ported modules' generated C entries (`cargo xtask abi-gen --exports` from `ports.txt`):
/// `lean_obj::export!` invocations only (spec 016 FR12).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-lake.rs";);

/// Every entry point of the ported modules, referenced from `lake` so the linker keeps them:
/// the interpreter finds them by name.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-lake.rs";);

#[cfg(not(slean_non_default_abi))]
#[path = "gen/encoders.rs"]
pub mod gen_encoders;
slean_version::if_lt_4_37! {
    slean_version::abi_non_default_leaf_mod!(pub mod gen_encoders = "lake/encoders.rs";);
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/decoders.rs"]
pub mod gen_decoders;
slean_version::if_lt_4_37! {
    slean_version::abi_non_default_leaf_mod!(pub mod gen_decoders = "lake/decoders.rs";);
}
