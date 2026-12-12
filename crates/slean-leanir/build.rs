//! Links `leanir` against Lean's library when `SLEAN_LINK_ARGS` names the link arguments file
//! written by `cargo xtask stdlib` (as `slean`'s). Without it, `leanir` is built without the
//! library, which keeps `cargo build` and CI fast and free of the Lean build.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(slean_leanir_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_LINK_ARGS");
    let Ok(path) = std::env::var("SLEAN_LINK_ARGS") else {
        return;
    };
    println!("cargo::rerun-if-changed={path}");
    let text =
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("SLEAN_LINK_ARGS={path}: {e}"));
    for arg in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        // A path only: `-l:libuv.a` names no file, and a missing file re-runs this script (and
        // recompiles the binary) on every build.
        if (arg.ends_with(".a") || arg.ends_with(".o")) && !arg.starts_with('-') {
            println!("cargo::rerun-if-changed={arg}");
        }
        println!("cargo::rustc-link-arg-bins={arg}");
    }
    println!("cargo::rustc-cfg=slean_leanir_linked");
}
