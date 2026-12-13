//! Sets `cfg(slean_leanchecker_linked)` when the toolchain's binary links Lean's compiled code: `SLEAN_LINK_ARGS`
//! names the link arguments `cargo xtask slean` writes for the multi-call binary (spec 004
//! FR26), whose package (slean-cli) reads them. `leanchecker`'s `main` calls into LeanChecker's compiled code
//! only then, so that `cargo build` and CI stay free of the Lean build.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(slean_leanchecker_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_LINK_ARGS");
    if std::env::var_os("SLEAN_LINK_ARGS").is_some() {
        println!("cargo::rustc-cfg=slean_leanchecker_linked");
    }
}
