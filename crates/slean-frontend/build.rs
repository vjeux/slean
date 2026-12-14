//! Sets `cfg(slean_linked)` when the `slean` binary links Lean's frontend (see
//! `crates/slean-cli/build.rs` and `cargo xtask stdlib`), so the FFI to it is compiled only then.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(slean_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_INTERNAL_LINK_ARGS");
    if std::env::var_os("SLEAN_INTERNAL_LINK_ARGS").is_some() {
        println!("cargo::rustc-cfg=slean_linked");
    }
}
