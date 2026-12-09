//! Rust ports of Lean v4.36.0's `grind` tactic (`src/Lean/Meta/Tactic/Grind`, then
//! `src/Lean/Elab/Tactic/Grind`), one Rust module per Lean module (PORTING.md, kernel track).
//! Module paths mirror Lean's below `Lean.Meta.Tactic.Grind`: the port of
//! `Lean.Meta.Tactic.Grind.Arith.Types` is [`arith::types`]. Each port defines every global
//! symbol of its compiled module, so `cargo xtask slean` swaps the compiled module out;
//! `SLEAN_RUST` switches a port off and `SLEAN_RUST_CHECK` cross-checks it against the original.
#![allow(clippy::missing_safety_doc, non_upper_case_globals)]

pub mod ac;
pub mod anchor;
pub mod arith;
pub mod beta;
pub mod cast_like;
pub mod check_result;
pub mod ctor;
pub mod ctor_idx;
pub mod diseq;
pub mod ematch_theorem_ptr;
mod entry;
pub mod eq_resolution;
pub mod ext;
pub mod filter;
pub mod forall_and;
pub mod forall_prop;
pub mod handles;
pub mod injection;

pub mod mark_accessible;
pub mod mark_nested_subsingletons;
pub mod monad;
pub mod order;
pub mod proj;
pub mod proof;
pub mod propagate;
pub mod refl_cmp;
pub mod theorems;
pub mod util;
pub mod var_rename;

#[path = "gen/exports.rs"]
pub mod exports;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = exports::entry_points();

    v.extend(ac::seq::entry_points());
    v.extend(arith::main::entry_points());
    v
}

/// The ports that still forward some entry points to the original: (module, real Rust entry
/// points, required ones), for `slean --slean-ported`.
pub fn port_status() -> Vec<(&'static str, usize, usize)> {
    Vec::new()
}
