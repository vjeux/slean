fn main() {
    println!("cargo:rustc-check-cfg=cfg(slean_non_default_abi)");
    println!("cargo:rerun-if-env-changed=DEP_SLEAN_VERSION_LEAN_MINOR");
    println!("cargo:rerun-if-changed=build.rs");
    let minor = std::env::var("DEP_SLEAN_VERSION_LEAN_MINOR").unwrap_or_else(|_| "36".into());
    if minor != "36" && minor != "conflict" {
        println!("cargo:rustc-cfg=slean_non_default_abi");
    }
}
