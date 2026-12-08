//! Embeds the checked-out commit (`SLEAN_IR_COMMIT`, empty outside a git checkout), recorded in
//! the traces of ahead-of-time objects as the slean-ir version that produced them.

fn main() {
    let commit = std::process::Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    println!("cargo:rustc-env=SLEAN_IR_COMMIT={commit}");
    println!("cargo:rerun-if-changed=../../.git/HEAD");
    println!("cargo:rerun-if-changed=../../.git/refs/heads");
    println!("cargo:rerun-if-changed=../../.git/packed-refs");
    // Object code (`slean-ir aot`, then `run --dynlib`) calls `slean_ir_throw`, which the
    // `slean-ir` binary references and exports.
    println!("cargo:rustc-link-arg-bins=-Wl,--export-dynamic-symbol=slean_ir_throw");
}
