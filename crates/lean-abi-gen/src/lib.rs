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
pub mod safe_views;
pub mod types;
pub mod views;

/// How a crate's port list is read (spec 016 FR67): `cargo xtask` sets its reader, which also
/// renders an attributed crate's `#[lean_export]` attributes and lean_ports! table (a crate that
/// has no ports.txt); without one, the crate's ports.txt.
static PORT_LIST: std::sync::OnceLock<fn(&std::path::Path) -> Option<String>> =
    std::sync::OnceLock::new();

/// Sets the port-list reader [`port_list`] uses (once; later calls change nothing).
pub fn set_port_list_reader(read: fn(&std::path::Path) -> Option<String>) {
    let _ = PORT_LIST.set(read);
}

/// A crate's port list, given its directory (`crates/<name>`).
pub fn port_list(dir: &std::path::Path) -> Option<String> {
    match PORT_LIST.get() {
        Some(read) => read(dir),
        None => std::fs::read_to_string(dir.join("ports.txt")).ok(),
    }
}
