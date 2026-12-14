//! Lean's side of slean-sat (perf-sat track, spec 028): compiled `Std` code replaced by
//! slean-sat's flat-buffer implementations (spec 002 DEC-5), reading Lean's objects through
//! lean-types. `ports.txt` lists the replaced declarations; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`. `SLEAN_RUST` switches a replacement off and
//! `SLEAN_RUST_CHECK` cross-checks it against the compiled original.

#![forbid(unsafe_code)]

slean_version::if_ge_4_36! {
    pub mod bitblast;
    pub mod lrat;
}
#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-sat-lean.rs";);

/// The C entries of the replacements: a reference from code the binary runs keeps them linked.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}
