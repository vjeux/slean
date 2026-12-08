//! Lean's tactic framework and built-in tactics (`src/Lean/Elab/Tactic`, `src/Lean/Meta/Tactic`
//! minus Simp and Grind), ported to Rust over lean-types and lean-obj (PORT-DESIGN.md, SAFETY.md;
//! owner: tactics).
//! One Rust file per Lean file, one function per definition, same names and order.

pub mod generic;
pub mod meta;
pub mod runtime;
pub mod selftest;

/// Every entry point of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = meta::tactic::repeat::glue::entry_points();
    v.extend(selftest::entry_points());
    v.extend(selftest::tactic_probes());
    v
}
