//! Links the `slean` binary against Lean's frontend when `SLEAN_LINK_ARGS` names the link
//! arguments file written by `cargo xtask stdlib` (Lean's generated C compiled against slean's
//! `lean.h`, plus the C++ parts not yet replaced). Without it, `slean` is built without the
//! frontend, which keeps `cargo build` and CI fast and free of the Lean build.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(slean_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_LINK_ARGS");
    let Ok(path) = std::env::var("SLEAN_LINK_ARGS") else {
        return;
    };
    println!("cargo::rerun-if-changed={path}");
    let text =
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("SLEAN_LINK_ARGS={path}: {e}"));
    for arg in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if arg.ends_with(".a") {
            println!("cargo::rerun-if-changed={arg}");
        }
        println!("cargo::rustc-link-arg-bins={arg}");
    }
    println!("cargo::rustc-cfg=slean_linked");
}
