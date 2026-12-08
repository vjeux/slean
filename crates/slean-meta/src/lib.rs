//! Rust implementations of the hot paths of Lean's elaborator (`Lean.Meta`: `whnf`, `isDefEq`,
//! `inferType`, `instantiateMVars`, type class resolution, discrimination trees, `simp`'s
//! rewriting) behind Lean's own API.
//!
//! Two modes (ELABORATOR.md):
//! - **exact**, the default: the same results, messages, declarations and heartbeats as Lean
//!   v4.36.0. A replacement follows the λRC IR of the Lean function it replaces and charges a
//!   heartbeat wherever that IR allocates a small object.
//! - **fast**, opt-in: algorithmic improvements, measured by the oracle.
//!
//! [`mode`] reads the run-time switches.

pub mod mode;
