//! bv_decide's SAT pipeline in plain Rust (perf-sat track, spec 002 DEC-9; perf/OPPORTUNITIES.md
//! "SAT solver"): no Lean objects and no `unsafe`, so everything here is unit-tested with a plain
//! `cargo test -p slean-sat`. The glue that reads Lean's objects and replaces compiled symbols
//! lives elsewhere and calls in.
//!
//! - [`lrat`]: an LRAT checker over flat `u32` buffers with exactly the verdicts of Lean v4.36.0's
//!   `Std.Tactic.BVDecide.LRAT.check` (`src/Std/Tactic/BVDecide/LRAT/Internal/*.lean`, Copyright
//!   (c) 2026 Lean FRO, LLC, Apache 2.0), including on malformed proofs. Its design follows the
//!   flat-array architecture of FastLRAT (<https://github.com/0xekez/FastLRAT>): one word buffer
//!   for the formula and the proof, a byte per atom for the assignment with an undo trail.

//! - [`aig`] and [`bitblast`]: `bv_decide`'s bitblaster and Tseitin translation over flat vectors,
//!   with exactly the AIG and the CNF of Lean v4.36.0's `Std.Sat.AIG` and
//!   `Std.Tactic.BVDecide.Bitblast` (spec 028 FR9).
//! - [`cache`]: the entries of the persistent cache of solver answers (`SLEAN_TUNE=sat-cache`).

#![forbid(unsafe_code)]

pub mod aig;
pub mod bitblast;
pub mod cache;
pub mod lrat;
pub mod rng;
