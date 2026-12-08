//! The first attempt's ports of Lean.Elab modules (frontend track, Dec 8), written against Lean's
//! generated C: old style, listed in PORTING.md, rewritten over lean-abi when the elaborator
//! comes up. Each defines every global symbol of its compiled module, so `cargo xtask slean`
//! swaps the compiled module out.
#![allow(clippy::missing_safety_doc, non_upper_case_globals)]

pub mod elab_error_utils;
pub mod elab_rec_app_syntax;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = elab_rec_app_syntax::entry_points();
    v.extend(elab_error_utils::entry_points());
    v
}
