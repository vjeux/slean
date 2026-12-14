//! Links the `slean` binary against Lean's frontend when `SLEAN_INTERNAL_LINK_ARGS` names the link
//! arguments file written by `cargo xtask stdlib` (Lean's generated C compiled against slean's
//! `lean.h`, plus the C++ parts not yet replaced). Without it, `slean` is built without the
//! frontend, which keeps `cargo build` and CI fast and free of the Lean build.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(slean_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_INTERNAL_LINK_ARGS");
    // `ported.txt` (next to the link arguments): the modules of Lean's implementation and
    // whether a Rust port replaces each, for `slean --slean-ported`.
    let out = std::path::PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("ported.txt");
    let Ok(path) = std::env::var("SLEAN_INTERNAL_LINK_ARGS") else {
        std::fs::write(&out, "").unwrap();
        return;
    };
    println!("cargo::rerun-if-changed={path}");
    let ported = std::path::Path::new(&path).with_file_name("ported.txt");
    println!("cargo::rerun-if-changed={}", ported.display());
    std::fs::write(&out, std::fs::read_to_string(&ported).unwrap_or_default()).unwrap();
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("SLEAN_INTERNAL_LINK_ARGS={path}: {e}"));
    for arg in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        // A path only: `-l:libuv.a` names no file, and a missing file re-runs this script (and
        // recompiles the binary) on every build.
        if arg.ends_with(".a") && !arg.starts_with('-') {
            println!("cargo::rerun-if-changed={arg}");
        }
        println!("cargo::rustc-link-arg-bins={arg}");
    }
    println!("cargo::rustc-cfg=slean_linked");
}
