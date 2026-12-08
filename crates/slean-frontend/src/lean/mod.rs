//! Rust ports of the modules of Lean v4.36.0's implementation (`src/Lean`) owned by the
//! frontend track, one Rust module per Lean module (PORTING.md). Each defines every global
//! symbol of the compiled module, so `cargo xtask slean` swaps the compiled module out.
#![allow(clippy::missing_safety_doc, non_upper_case_globals)]

pub mod private_name;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    private_name::entry_points().to_vec()
}
