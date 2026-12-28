//! Sets `cfg(slean_linked)` when the `slean` binary links Lean's frontend (see
//! `engines/slean-cli/build.rs` and `cargo xtask stdlib`), so the FFI to it is compiled only then.
//! Its test binaries link as the binary's crates do (spec 004 FR54).

include!("../../engines/slean-rt-core/build_support/test_link.rs");

fn main() {
    test_link("../..");
    println!("cargo::rustc-check-cfg=cfg(slean_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_INTERNAL_LINK_ARGS");
    // spec 002 FR28/FR29: linked whenever `xtask slean` names the link, and wherever slean-cli
    // links the pure-Rust binary by itself (slean-rt as the runtime, any target but Windows).
    // The shell's entry is slean-rt's (`startup`, its `lean-lib` feature: this crate's
    // `slean-runtime`), which every linked build has.
    if std::env::var_os("CARGO_FEATURE_SLEAN_RUNTIME").is_some()
        && (std::env::var_os("SLEAN_INTERNAL_LINK_ARGS").is_some()
            || std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("windows"))
    {
        println!("cargo::rustc-cfg=slean_linked");
    }
}
