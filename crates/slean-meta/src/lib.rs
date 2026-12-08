//! Lean's elaborator core (`Lean.Meta`) in Rust, behind Lean's own symbols and object layouts:
//! `whnf`, `isDefEq`, `inferType`, `instantiateMVars`, type class resolution, discrimination
//! trees, the unifier and the simp engine (ELABORATOR.md).
//!
//! Each replacement is exported under the C symbol Lean's compiled code calls (a C++ extern, or a
//! hook added by `lean-patches/0050-meta-*.patch`), works on Lean's own objects, and is compared
//! with Lean's implementation call by call under `SLEAN_CROSSCHECK=1`. [`mode`] reads the
//! run-time switches; [`heartbeat`] charges the heartbeats of allocations a replacement elides.
//!
//! Replacements:
//! - [`level_params`]: `Expr.instantiateLevelParams` (lean-patches/0050).
#![allow(clippy::missing_safety_doc)]

pub mod heartbeat;
pub mod level_params;
pub mod mode;
pub mod ptrmap;
