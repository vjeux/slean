//! Links the library with the arguments that `cargo xtask slean` writes for the binary (slean-cli's build script reads them
//! too). Without them, as in `cargo check`, there's nothing to link it with.

fn main() {
    println!("cargo::rerun-if-env-changed=SLEAN_INTERNAL_LINK_ARGS");
    // spec 010 FR67: the C library's math functions ahead of Rust's own, as in the binary.
    println!("cargo::rustc-link-lib=m");
    let Ok(path) = std::env::var("SLEAN_INTERNAL_LINK_ARGS") else {
        return;
    };
    println!("cargo::rerun-if-changed={path}");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("SLEAN_INTERNAL_LINK_ARGS={path}: {e}"));
    for arg in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        println!("cargo::rustc-cdylib-link-arg={arg}");
    }
}
