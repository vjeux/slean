//! Lean's elaborator (`src/Lean/Elab`) and language processor (`src/Lean/Language`), ported to
//! Rust over lean-abi's views (PORT-DESIGN.md; owner: frontend): term and command elaborators,
//! definitions and recursion, `do`, deriving, info trees, snapshots and the command driver. One
//! Rust file per Lean file, one function per definition, same names and order.
//!
//! [`legacy`] holds the first attempt's ports (written against Lean's generated C), listed in
//! PORTING.md and rewritten in this crate's style when their area comes up.

pub mod error_utils;
pub mod error_utils_safe;
pub mod info_tree_main;
pub mod legacy;
pub mod rec_app_syntax;

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = error_utils::entry_points();
    v.extend(legacy::entry_points());
    v
}
