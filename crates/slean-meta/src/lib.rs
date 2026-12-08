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
//! - [`discr_tree`]: `Lean.Meta.DiscrTree.Types`.
//! - [`basic`]: the `MetaM` handle over slean-core's `CoreM` (contexts, state cells, save/restore) and
//!   `Lean.Meta.Basic`'s telescopes, local instances and `isClass?`.
//! - [`synth_instance`]: `Lean.Meta.SynthInstance` (the tabled resolution engine and the cached entry
//!   points); [`synth_instance_entry`]: its exported symbols.
#![allow(clippy::missing_safety_doc)]

pub mod basic;
pub mod basic_rt;
pub mod discr_tree;
pub mod format;
pub mod heartbeat;
pub mod imports;
pub mod lean;
pub mod level_params;
pub mod mode;
pub mod ptrmap;
pub mod synth_instance;
pub mod synth_instance_entry;
pub mod synth_instance_rt;
pub mod term;
pub mod term_rt;

/// Every C symbol slean-meta exports, for binaries to reference so the linker keeps them (Lean's
/// compiled code, which calls them, comes later on the link line).
pub fn entry_points() -> &'static [*const ()] {
    struct Syms(Vec<*const ()>);
    // SAFETY: function and static addresses, never written.
    unsafe impl Sync for Syms {}
    unsafe impl Send for Syms {}
    static SYMS: std::sync::OnceLock<Syms> = std::sync::OnceLock::new();
    &SYMS
        .get_or_init(|| {
            let mut v = vec![level_params::slean_meta_instantiate_level_params as *const ()];
            v.extend(discr_tree::entry_points());
            v.extend(synth_instance_entry::entry_points());
            Syms(v)
        })
        .0
}

/// The monad handles and their runtime operations, for `use slean_meta::prelude::*`.
pub mod prelude {
    pub use crate::basic_rt::{MetaM, MetaOps};
    pub use crate::imports::MetaResult;
    pub use crate::term_rt::{TermM, TermOps, TermResult};
    pub use slean_core::rt::core_m::{CoreM, CoreOps, CoreResult};
    pub use slean_core::rt::trace::TraceM;
}
