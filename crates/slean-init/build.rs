use std::path::PathBuf;

fn main() {
    println!("cargo:rustc-check-cfg=cfg(slean_non_default_abi)");
    println!("cargo:rerun-if-env-changed=DEP_SLEAN_VERSION_LEAN_MINOR");
    println!("cargo:rerun-if-changed=build.rs");
    // The sat lane's tests define compiled originals of Std.Sat (`slean_lean_<symbol>`) that the
    // export glue's forwarders find in the executable's dynamic symbol table, as in the slean
    // binaries (linked with `-rdynamic`): export those, so the linker still drops the rest.
    if std::env::var("CARGO_CFG_TARGET_VENDOR").is_ok_and(|v| v == "apple") {
        println!("cargo:rustc-link-arg-tests=-Wl,-exported_symbol,_slean_lean_l_Std_Sat_*");
    } else {
        println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=slean_lean_l_Std_Sat_*");
    }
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
