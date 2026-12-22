//! Sets `cfg(slean_lake_linked)`, `cfg(slean_leanexport_linked)` and `cfg(slean_leanchecker_linked)`
//! when the toolchain's binary links Lean's compiled code: `SLEAN_INTERNAL_LINK_ARGS` names the link
//! arguments `cargo xtask slean` writes for the multi-call binary (spec 004 FR26), whose package
//! (slean-cli) reads them. The tools' `main`s (src/tools) call into Lake's, LeanExport's and
//! LeanChecker's compiled code only then, so that `cargo build` and CI stay free of the Lean build.
//! Its test binaries link as the binary's crates do (spec 004 FR54).

include!("../../engines/slean-rt-core/build_support/test_link.rs");

fn main() {
    test_link("../..");
    println!("cargo::rerun-if-env-changed=SLEAN_INTERNAL_LINK_ARGS");
    for cfg in [
        "slean_lake_linked",
        "slean_leanexport_linked",
        "slean_leanchecker_linked",
    ] {
        println!("cargo::rustc-check-cfg=cfg({cfg})");
        // spec 002 FR28/FR29: as slean-frontend's `slean_linked`.
        if std::env::var_os("SLEAN_INTERNAL_LINK_ARGS").is_some()
            || (std::env::var_os("CARGO_FEATURE_SLEAN_RUNTIME").is_some()
                && std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("windows"))
        {
            println!("cargo::rustc-cfg={cfg}");
        }
    }
}
