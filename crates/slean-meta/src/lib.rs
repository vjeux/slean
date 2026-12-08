//! Lean's elaborator core (`Lean.Meta`) in Rust, behind Lean's own symbols and object layouts:
//! `whnf`, `isDefEq`, `inferType`, instantiation, type class resolution, discrimination trees,
//! `Match`, constructions and the simp engine (ELABORATOR.md, PORTING.md).
//!
//! Each port is exported under the C symbols Lean's compiled code calls (a whole module, or a
//! function hook added by `lean-patches/0050-meta-*.patch`), works on Lean's own objects, and
//! honors the framework's switches (slean-leanobj's `port`: `SLEAN_RUST`, `SLEAN_RUST_CHECK`).
//! [`mode`] holds the fast-mode switches; [`heartbeat`] charges the heartbeats of allocations a
//! port elides.
//!
//! Ports:
//! - [`level_params`]: `Expr.instantiateLevelParams` (function hook, lean-patches/0050).
#![allow(clippy::missing_safety_doc)]

pub mod heartbeat;
pub mod level_params;
pub mod mode;
pub mod ptrmap;

/// Every C symbol slean-meta exports, for binaries to reference so the linker keeps them (Lean's
/// compiled code, which calls them, comes later on the link line).
pub fn entry_points() -> &'static [*const ()] {
    struct Syms([*const (); 1]);
    // SAFETY: function addresses, never written.
    unsafe impl Sync for Syms {}
    static SYMS: Syms = Syms([level_params::slean_meta_instantiate_level_params as *const ()]);
    &SYMS.0
}
