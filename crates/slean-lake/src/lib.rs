//! Ports of Lake's modules (`src/lake/Lake`), one Rust module per Lean module, for slean's
//! `lake` (LAKE.md). A ported module defines the compiled module's required C symbols on Lean's
//! objects; `cargo xtask slean` links the original under `slean_lean_<symbol>` for `SLEAN_RUST`
//! and `SLEAN_RUST_CHECK` (slean-leanobj's `port`).

pub mod build;
pub mod config;
pub mod util;

/// The ported modules' generated C entries (`cargo xtask abi-gen --exports` from `ports.txt`):
/// `lean_obj::export!` invocations only (spec 016 FR12).
#[path = "gen/exports.rs"]
pub mod exports;

/// Every entry point of the ported modules, referenced from `lake` so the linker keeps them:
/// the interpreter finds them by name.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = exports::entry_points();
    v.extend(util::casing::entry_points());
    v.extend(util::string::entry_points());
    v.extend(util::name::entry_points());
    v.extend(util::file_path::entry_points());
    v.extend(util::exit::entry_points());
    v.extend(util::error::entry_points());
    v.extend(util::small::entry_points());
    v.extend(util::date::entry_points());
    v.extend(build::trace_entry_points());
    v.extend(build::key::entry_points());
    v.extend(config::entry_points());
    v
}
