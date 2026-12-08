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
    // slean-core's test entry points (crates/slean-core/tests/lean).
    v.extend(slean_core::selftest::entry_points());
    // The new-style ports of slean-core (PORT-DESIGN.md).
    // Lean.ScopedEnvExtension, on the safe API (slean-env, generated export! entries).
    v.extend(slean_env::exports::entry_points());
    v.extend(slean_core::environment::entry_points());
    v.extend(slean_core::env_extension::entry_points());
    v.shrink_to_fit();
    v
}

/// Debugging: entry points whose Lean name contains one of `SLEAN_ENV_FORWARD`'s comma-separated
/// substrings run the original.
pub(crate) fn dbg_forward(decl: &str) -> bool {
    static PATS: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();
    PATS.get_or_init(|| {
        std::env::var("SLEAN_ENV_FORWARD")
            .map(|s| {
                s.split(',')
                    .filter(|p| !p.is_empty())
                    .map(String::from)
                    .collect()
            })
            .unwrap_or_default()
    })
    .iter()
    .any(|p| decl.contains(p.as_str()))
}
