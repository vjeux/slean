//! `Std.Sat.*` and `Std.Tactic.BVDecide.*`: bv_decide's Std side (perf-sat lane; spec 002 FR29,
//! spec 028). One file per Lean module at its lean-calls path (`lean_std/sat/aig/cnf.rs`), its
//! declarations in `ports.txt`'s `sat` section; `Std.Tactic.BVDecide.LRAT.Internal.Checker` and
//! `Std.Tactic.BVDecide.Reflect` are swapped by slean-sat-lean (a module has one swapping crate).
//!
//! Built for Lean v4.36 only (spec 036 FR4): these modules' Lean source differs on v4.33-v4.35
//! (`toCNF` and its `State`/`Cache` take `AIG Nat`, not a generic `AIG α`) and on v4.37
//! (`Std.Sat.AIG.Basic`, Substructure, BVExpr.Basic), so `ports-compat.txt` holds their entries
//! there and the compiled originals run.

slean_version::if_4_36! {
    pub mod lean_std;
}
