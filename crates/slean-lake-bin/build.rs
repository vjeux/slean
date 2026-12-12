//! Links `lake` against Lean's Lake when `SLEAN_LAKE_LINK_ARGS` names the link arguments file
//! written by `cargo xtask stdlib` (Lake's, Lean's, Std's and Init's generated C compiled against
//! slean's `lean.h`, with `LakeMain`'s C `main` renamed `slean_lake_main`, plus the C++ parts not
//! yet replaced). Without it, `lake` is built without Lake, which keeps `cargo build` and CI fast
//! and free of the Lean build.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(slean_lake_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_LAKE_LINK_ARGS");
    let Ok(path) = std::env::var("SLEAN_LAKE_LINK_ARGS") else {
        return;
    };
    println!("cargo::rerun-if-changed={path}");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("SLEAN_LAKE_LINK_ARGS={path}: {e}"));
    for arg in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        // A path only: `-l:libuv.a` names no file, and a missing file re-runs this script (and
        // recompiles the binary) on every build.
        if (arg.ends_with(".a") || arg.ends_with(".o")) && !arg.starts_with('-') {
            println!("cargo::rerun-if-changed={arg}");
        }
        println!("cargo::rustc-link-arg-bins={arg}");
    }
    println!("cargo::rustc-cfg=slean_lake_linked");
}
