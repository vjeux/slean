use std::path::PathBuf;

fn main() {
    println!("cargo:rustc-check-cfg=cfg(slean_non_default_abi)");
    println!("cargo:rerun-if-env-changed=DEP_SLEAN_VERSION_LEAN_MINOR");
    println!("cargo:rerun-if-env-changed=DEP_SLEAN_VERSION_LEAN_VERSION");
    println!("cargo:rerun-if-changed=build.rs");
    let minor = std::env::var("DEP_SLEAN_VERSION_LEAN_MINOR").unwrap_or_else(|_| "36".into());
    if minor == "36" || minor == "conflict" {
        return;
    }
    println!("cargo:rustc-cfg=slean_non_default_abi");
    let version =
        std::env::var("DEP_SLEAN_VERSION_LEAN_VERSION").unwrap_or_else(|_| format!("4.{minor}.0"));
    let manifest_dir = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let abi_dir = manifest_dir
        .join("../../target/lean-abi")
        .join(format!("4.{minor}"));
    let stamp = abi_dir.join("stamp.txt");
    println!("cargo:rerun-if-changed={}", stamp.display());
    let mod_rs = abi_dir.join("lean-types/gen/mod.rs");
    if !mod_rs.is_file() {
        panic!(
            "missing generated Lean 4.{minor} views at {}; run:\n  cargo xtask abi-gen --safe --calls --lean-version {version}",
            mod_rs.display()
        );
    }
}
