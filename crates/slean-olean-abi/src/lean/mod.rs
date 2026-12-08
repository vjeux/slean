//! Ports of Lean v4.36.0's compiled Lean modules owned by the olean/db track (PORTING.md):
//! each defines the module's required C symbols on Lean's objects. A port starts as a
//! forwarding skeleton (`cargo xtask port-stubs`) and replaces forwarders with Rust entry point
//! by entry point, each cross-checked against the original under `SLEAN_RUST_CHECK`.

#[macro_use]
mod macros;
pub(crate) mod data;
pub mod environment;

/// Per ported module: (module, real Rust entry points, required entry points).
pub fn port_status() -> Vec<(&'static str, usize, usize)> {
    vec![environment::status()]
}

/// Every entry point of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = environment::entry_points();
    v.shrink_to_fit();
    v
}
