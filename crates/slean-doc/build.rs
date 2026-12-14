use std::path::PathBuf;

fn main() {
    println!("cargo:rustc-check-cfg=cfg(slean_non_default_abi)");
    println!("cargo:rerun-if-env-changed=DEP_SLEAN_VERSION_LEAN_MINOR");
    println!("cargo:rerun-if-changed=build.rs");
    let minor = std::env::var("DEP_SLEAN_VERSION_LEAN_MINOR").unwrap_or_else(|_| "36".into());
    if minor == "36" || minor == "conflict" {
        return;
    }
    println!("cargo:rustc-cfg=slean_non_default_abi");
    let manifest_dir = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let stamp = manifest_dir
        .join("../../target/lean-abi")
        .join(format!("4.{minor}/stamp.txt"));
    println!("cargo:rerun-if-changed={}", stamp.display());
}
