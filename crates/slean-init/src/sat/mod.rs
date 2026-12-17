//! `Std.Sat.*` and `Std.Tactic.BVDecide.*`: bv_decide's Std side (perf-sat lane; spec 002 FR29,
//! spec 028). One file per Lean module at its lean-types path (`lean_std/sat/aig/cnf.rs`), each
//! declaration's C entry its function's `#[lean_export]` attribute (spec 016 FR67);
//! `Std.Tactic.BVDecide.LRAT.Internal.Checker` and `Std.Tactic.BVDecide.Reflect` are swapped by
//! slean-sat-lean (a module has one swapping crate).

pub mod lean_std;
