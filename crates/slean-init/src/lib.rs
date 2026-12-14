//! Lean's `Init` and `Std` in Rust (spec 002 FR29, DEC-14). vjeux, Dec 14: "build the full zero-C
//! compiler. This is the whole point of the project." slean links no Lean-generated C at the end:
//! `cargo build --release -p slean-cli` builds the whole toolchain, with no `libInit.a`, no
//! `libStd.a` and no `SLEAN_INTERNAL_LINK_ARGS`.
//!
//! # How a port plugs in
//!
//! As every other port (PORTING.md): a declaration listed in `ports.txt` gets its C entry (`l_…`)
//! from `cargo xtask abi-gen --exports` (`gen/exports.rs`, never edited by hand), so compiled
//! callers, `lean_calls::…` callers and the IR interpreter all bind to the Rust function (spec 002
//! DEC-8). A module with a ported declaration swaps whole: its other required symbols forward to
//! its compiled original, which the build keeps in `libInitStdOriginals.a` while anything forwards
//! to it (spec 002 FR28, FR29). Callers in Rust then call the port directly
//! (`cargo xtask direct-calls --write`), in the same batch.
//!
//! # Layout: one lane per module, disjoint files
//!
//! Five lanes port in parallel, each in its own module and its own section of `ports.txt`, so no
//! two lanes touch one file:
//!
//! | Module | Lane | Lean modules |
//! |---|---|---|
//! | [`system`] | runtime | `Init.System.*`, `Init.Dynamic`, `Std.Internal.*`, `Std.Sync.*`, `Std.Time.*` |
//! | [`core_data`] | frontend | `Init.Prelude`, `Init.Core`, `Init.Meta.*`, Init's containers, strings and formatting, `Std.Data.*` |
//! | [`arith`] | perf-kernel | `Init.Data.{Nat,Int,Fin,UInt,SInt,BitVec,Rat,Float}.*` |
//! | [`tactics`] | tactics | `Init.Tactics`, `Init.Omega.*`, `Init.Grind.*`, `Init.Simproc*`, `Std.Tactic.Do.*` |
//! | [`sat`] | perf-sat | `Std.Sat.*`, `Std.Tactic.BVDecide.*` (but the two modules slean-sat-lean swaps) |
//! | [`builtins`] | elaborator core | builtin attributes' registrations, `initialize_Init`, `initialize_Std` |
//!
//! Inside a lane's module, one Rust file per Lean module at the path of its lean-calls module
//! (`lean_calls::lean_std::sat::aig::cnf` → `sat/lean_std/sat/aig/cnf.rs`), one function per
//! declaration, named as in Lean (snake case) and citing its Lean source. A module whose functions
//! two lanes need is ported by the lane its prefix names above; a module is swapped by one crate
//! only.
//!
//! # Dependencies
//!
//! Only the layer below every crate that calls `Init` and `Std` (lean-obj, lean-types, lean-calls,
//! lean-containers, slean-rt, slean-leanobj, slean-hash, slean-version): slean-data, slean-core,
//! slean-meta and the rest call slean-init, so it depends on none of them. A Rust twin of an Init
//! function living in one of those crates moves down here.

#![forbid(unsafe_code)]

pub mod derive_rt;
/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived/mod.rs"]
pub mod derived;

pub mod arith;
pub mod builtins;
pub mod core_data;
pub mod sat;
pub mod system;
pub mod tactics;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-init.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-init.rs";);

/// The C entries of the ports: a reference from code the binary runs keeps them linked.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

#[path = "gen/constants.rs"]
pub mod gen_constants;
