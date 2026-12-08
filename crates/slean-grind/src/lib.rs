//! Rust ports of Lean v4.36.0's `grind` tactic (`src/Lean/Meta/Tactic/Grind`, then
//! `src/Lean/Elab/Tactic/Grind`), one Rust module per Lean module (PORTING.md, kernel track).
//! Module paths mirror Lean's below `Lean.Meta.Tactic.Grind`: the port of
//! `Lean.Meta.Tactic.Grind.Arith.Types` is [`arith::types`]. Each port defines every global
//! symbol of its compiled module, so `cargo xtask slean` swaps the compiled module out;
//! `SLEAN_RUST` switches a port off and `SLEAN_RUST_CHECK` cross-checks it against the original.
#![allow(clippy::missing_safety_doc, non_upper_case_globals)]

pub mod arith;
pub mod cast_like;
pub mod check_result;
pub mod synth_instance;
mod util;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = arith::types::entry_points();
    v.extend(check_result::entry_points());
    v.extend(cast_like::entry_points());
    v.extend(synth_instance::entry_points());
    v
}
