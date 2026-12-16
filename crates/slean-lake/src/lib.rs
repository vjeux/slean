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
/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
/// Kept at crate root on the default build so `cargo fmt` descends into `src/gen/derived/`.
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
/// `lake`'s `main` (`LakeMain`): compiled `Lake.cli` run as Lean's generated C `main` runs it, on
/// every version.
pub mod lake_main;

// spec 036 FR4: on <= v4.34 Lake runs wholly as the version's own compiled code; on >= v4.37
// `build::actions` (`Lake.Build.Actions`, including `Lake.compileExe`'s link planner) runs ported
// while the rest of Lake stays compiled; full Lake ports run on v4.35 and v4.36.
slean_version::if_ge_4_35! {
    slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-lake.rs";);
    slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-lake.rs";);
    slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-lake.rs";);

    pub mod build;
    pub mod util;

    slean_version::if_lt_4_37! {
        pub mod check;
        pub mod cli;
        pub mod compat_entries;
        pub mod config;
        pub mod dsl;
        pub mod load;
        pub mod reservoir;
        pub mod toml;
        pub mod version;

        #[cfg(slean_non_default_abi)]
        #[path = "../compat/v4_35/encoders.rs"]
        pub mod gen_encoders;
        #[cfg(slean_non_default_abi)]
        #[path = "../compat/v4_35/decoders.rs"]
        pub mod gen_decoders;
    }

    /// Every entry point of the ported modules, referenced from `lake` so the linker keeps them:
    /// the interpreter finds them by name.
    pub fn entry_points() -> Vec<*const ()> {
        exports::entry_points()
    }
}

/// The ported modules' generated C entries (`cargo xtask abi-gen --exports` from `ports.txt`):
/// `lean_obj::export!` invocations only (spec 016 FR12).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/encoders.rs"]
pub mod gen_encoders;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/decoders.rs"]
pub mod gen_decoders;

/// No ported entry points on v4.33 and v4.34 (Lake is Lean's compiled code there).
slean_version::if_lt_4_35! {
    pub fn entry_points() -> Vec<*const ()> {
        Vec::new()
    }
}
