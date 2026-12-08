//! Rust ports of Lean v4.36.0's `grind` tactic (`src/Lean/Meta/Tactic/Grind`, then
//! `src/Lean/Elab/Tactic/Grind`), one Rust module per Lean module (PORTING.md, kernel track).
//! Module paths mirror Lean's below `Lean.Meta.Tactic.Grind`: the port of
//! `Lean.Meta.Tactic.Grind.Arith.Types` is [`arith::types`]. Each port defines every global
//! symbol of its compiled module, so `cargo xtask slean` swaps the compiled module out;
//! `SLEAN_RUST` switches a port off and `SLEAN_RUST_CHECK` cross-checks it against the original.
#![allow(clippy::missing_safety_doc, non_upper_case_globals)]

pub mod ac;
pub mod arith;
pub mod cast_like;
pub mod check_result;
pub mod ematch_theorem_ptr;
mod entry;

pub mod monad;
pub mod order;
pub mod synth_instance;
pub mod theorems;
mod util;
pub mod var_rename;
mod var_rename_entry;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = arith::types::entry_points();
    v.extend(check_result::entry_points());
    v.extend(cast_like::entry_points());
    v.extend(synth_instance::entry_points());
    v.extend(var_rename::entry_points());
    v.extend(ac::var_rename::entry_points());
    v.extend(ac::seq::entry_points());
    v.extend(ac::to_expr::entry_points());
    v.extend(arith::cutsat::var_rename::entry_points());
    v.extend(arith::linear::var_rename::entry_points());
    v.extend(arith::linear::to_expr::entry_points());
    v.extend(theorems::entry_points());
    v.extend(arith::util::entry_points());
    v.extend(ematch_theorem_ptr::entry_points());
    v.extend(order::struct_id::entry_points());
    v.extend(arith::is_relevant::entry_points());
    v.extend(arith::main::entry_points());
    v.extend(arith::comm_ring::ring_id::entry_points());
    v
}

/// The ports that still forward some entry points to the original: (module, real Rust entry
/// points, required ones), for `slean --slean-ported`.
pub fn port_status() -> Vec<(&'static str, usize, usize)> {
    vec![theorems::status()]
}
