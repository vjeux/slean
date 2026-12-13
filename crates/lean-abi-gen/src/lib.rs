//! The generator of slean's glue: lean-calls, lean-types' safe views, the port exports and the
//! closed constants (PORT-DESIGN.md), run by `cargo xtask abi-gen`.
//!
//! - [`types`] (frontend track): what every Lean type becomes in Rust ([`types::RustTy`]), from the
//!   layouts Lean's compiler stores in the .olean files, and the views generated from them.
//! - [`calls`] (IR track): typed calls, skeletons and symbol forms from the compiled IR.

#![forbid(unsafe_code)]

pub mod builtins;
pub mod calls;
pub mod derive_attrs;
pub mod derive_default;
pub mod derive_lams;
pub mod derive_rpc;
pub mod encoders;
pub mod safe_views;
pub mod types;
pub mod views;
