//! Lean's language server (`src/Lean/Server`, `src/Lean/Widget`), ported to Rust on lean-obj's
//! safe API (SAFETY.md tier 3; owner: server). One Rust file per Lean file, one
//! function per definition. Their C entries are their functions' `#[lean_export]` attributes
//! (spec 016).

#![forbid(unsafe_code)]

pub mod compiler;

pub mod library_suggestions;

pub mod server;
/// Proof-state snapshot RPC for AI tactic search (spec 032; perf-snapshot track).
pub mod snapshot_rpc;
pub mod support;
pub mod widget;

pub mod derive_rpc_generic;
pub mod derive_rpc_rt;
pub mod library_suggestions_startup;
pub mod options_startup;
pub mod rpc_packets;
pub mod server_startup;
