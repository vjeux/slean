//! Ports of Lake's modules (`src/lake/Lake`), one Rust module per Lean module, for slean's
//! `lake` (LAKE.md), on lean-obj's safe API (SAFETY.md tier 3). Their C entries are generated
//! `lean_obj::export!` invocations (`gen/exports.rs`, from `ports.txt`); `cargo xtask slean` links
//! the originals under `slean_lean_<symbol>` (the older Lean versions' own code, below).
//!
//! On Lean v4.33 and v4.34 Lake runs as the version's own compiled code (its sources drifted from
//! the v4.36 ports in over a hundred declarations): only `lake_main` is built, and `l_Lake_cli` is
//! Lean's (spec 036 FR4).

#![forbid(unsafe_code)]

// The unit-test binary links the runtime without Lean's compiled Init: slean-init defines the Init
// functions the runtime calls (spec 010 FR20).
#[cfg(test)]
use slean_init as _;

#[cfg(test)]
mod link_tests {
    /// spec 026 FR8: lean-types' `Eq` of `Expr` and `Level` calls `lean_expr_eqv` and
    /// `lean_level_eq` (lean-glue's direct imports), which slean-leanobj exports beside their ports:
    /// this crate's unit tests, which link no slean-frontend, link and run them.
    #[test]
    fn lean_types_equalities_link_without_the_frontend() {
        use lean_obj::{Obj, Value};
        let e: lean_types::lean::expr::Expr = Value::from_obj(Obj::boxed(0));
        assert!(e == e.clone());
        let l: lean_types::lean::level::Level = Value::from_obj(Obj::boxed(0));
        assert!(l == l.clone());
    }
}
/// spec 037 FR4: prebuilt dependencies from the CDN (every Lean version: slean's `lake` front
/// end reads `--no-cdn`).
pub mod cdn;
/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
/// Kept at crate root so `cargo fmt` descends into `src/gen/derived/`.
#[path = "gen/derived/mod.rs"]
pub mod derived;
/// `lake`'s `main` (`LakeMain`): compiled `Lake.cli` run as Lean's generated C `main` runs it.
pub mod lake_main;
/// spec 038 FR2: modules held in `.slean` files, as Lake's builds and the CDN see them.
pub mod slean_files;
/// The toolchain a workspace builds with: `lean`, its sysroot and its version line.
pub mod toolchain;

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

/// Every entry point of the ported modules, referenced from `lake` so the linker keeps them:
/// the interpreter finds them by name.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

/// The ported modules' generated C entries (`cargo xtask abi-gen --exports` from `ports.txt`):
/// `lean_obj::export!` invocations only (spec 016 FR12).
#[path = "gen/exports.rs"]
pub mod exports;

#[path = "gen/constants.rs"]
pub mod gen_constants;

/// No ported entry points on v4.33 and v4.34 (Lake is Lean's compiled code there).
slean_version::if_lt_4_35! {
    pub fn entry_points() -> Vec<*const ()> {
        Vec::new()
    }
}
