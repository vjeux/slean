//! Lean's side of slean-sat (perf-sat track, spec 028): compiled `Std` code replaced by
//! slean-sat's flat-buffer implementations (spec 002 DEC-5), reading Lean's objects through
//! lean-types. `ports.txt` lists the replaced declarations; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`. `SLEAN_RUST` switches a replacement off and
//! `SLEAN_RUST_CHECK` cross-checks it against the compiled original.

#![forbid(unsafe_code)]

pub mod bitblast;
#[path = "gen/exports.rs"]
pub mod exports;
pub mod lrat;

/// The C entries of the replacements: a reference from code the binary runs keeps them linked.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}
