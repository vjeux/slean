//! The first attempt's ports of Lean core modules (frontend track, Dec 8), written against Lean's
//! generated C: old style, listed in PORTING.md, rewritten over lean-abi when core comes up
//! (olean/db). Each defines every global symbol of its compiled module, so `cargo xtask slean`
//! swaps the compiled module out.
#![allow(clippy::missing_safety_doc, non_upper_case_globals)]

pub mod aux_recursor;
pub mod deprecated_module;
mod format;
pub mod head_index;
pub mod hygiene;
pub mod internal_exception_id;
pub mod load_dynlib;
mod map_decl_ext;
pub mod modifiers;
mod options;
pub mod original_const_kind;
pub mod private_name;
pub mod proj_fns;
pub mod runtime;
pub mod to_level;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = private_name::entry_points().to_vec();
    v.extend(runtime::entry_points());
    v.extend(internal_exception_id::entry_points());
    v.extend(load_dynlib::entry_points());
    v.extend(to_level::entry_points());
    v.extend(modifiers::entry_points());
    v.extend(hygiene::entry_points());
    v.extend(head_index::entry_points());
    v.extend(original_const_kind::entry_points());
    v.extend(aux_recursor::entry_points());
    v.extend(deprecated_module::entry_points());
    v.extend(proj_fns::entry_points());
    v
}
