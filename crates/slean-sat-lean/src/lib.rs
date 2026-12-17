//! Lean's side of slean-sat (perf-sat track, spec 028): compiled `Std` code replaced by
//! slean-sat's flat-buffer implementations (spec 002 DEC-5), reading Lean's objects through
//! lean-types. `ports.txt` lists the replaced declarations; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`.

#![forbid(unsafe_code)]

pub mod bitblast;
pub mod lrat;
pub mod module_init;

/// The C entries of the replacements: a reference from code the binary runs keeps them linked.
pub fn entry_points() -> Vec<*const ()> {
    module_init::entry_points()
}
