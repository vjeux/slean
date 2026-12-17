//! The entry points of the olean/db track's ported Lean modules (generated `export!` entries in
//! slean-env) and of slean-core's test entry points, referenced from the binary so the linker
//! keeps them.

/// Per old-style ported module: (module, real Rust entry points, required entry points). Every
/// port of this track is on `export!` (slean-env), whose coverage the scoreboard reads.
pub fn port_status() -> Vec<(&'static str, usize, usize)> {
    Vec::new()
}

/// Every entry point of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = Vec::new();
    // slean-core's test entry points (crates/slean-core/tests/lean, and tests/abi's of the
    // generated glue: `cargo xtask abi-selftest`).
    v.extend(slean_lean::core::selftest::entry_points());
    v.extend(slean_lean::core::abi_selftest::entry_points());
    v.shrink_to_fit();
    v
}
