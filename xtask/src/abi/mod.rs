//! What `cargo xtask abi-gen` and `cargo xtask abi-verify` read of Lean's .olean files and
//! compiled IR (formerly the lean-abi-gen crate): the layouts lean-types' items are checked
//! against, and the port blocks, init schedules and symbol forms the attributes and
//! module-initializer tables are checked against.
//!
//! - [`types`] (frontend track): what every Lean type becomes in Rust ([`types::RustTy`]), from the
//!   layouts Lean's compiler stores in the .olean files, and the views generated from them.
//! - [`calls`] (IR track): typed calls, skeletons and symbol forms from the compiled IR.

pub mod builtins;
pub mod calls;
pub mod derive_attrs;
pub mod derive_default;
pub mod derive_rpc;
pub mod safe_views;
pub mod types;
pub mod views;

/// A crate's port list, given its directory (`crates/<name>`): its attributes and lean_ports!
/// table, as `cargo xtask` reads them (spec 016 FR67).
pub fn port_list(dir: &std::path::Path) -> Option<String> {
    crate::lean_export::ports_text_raw(dir).ok()
}

#[cfg(test)]
mod tests_exports;
#[cfg(test)]
mod tests_safe_views;
