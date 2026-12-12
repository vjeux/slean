//! Links the `leanchecker` binary against the Lean libraries `cargo xtask slean` builds, when
//! SLEAN_LEANCHECKER_LINK_ARGS names its link-argument file (one argument per line).

fn main() {
    println!("cargo::rustc-check-cfg=cfg(slean_leanchecker_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_LEANCHECKER_LINK_ARGS");
    let Ok(path) = std::env::var("SLEAN_LEANCHECKER_LINK_ARGS") else {
        return;
    };
    println!("cargo::rerun-if-changed={path}");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("SLEAN_LEANCHECKER_LINK_ARGS={path}: {e}"));
    for arg in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        // A path only: `-l:libuv.a` names no file, and a missing file re-runs this script (and
        // recompiles the binary) on every build.
        if (arg.ends_with(".a") || arg.ends_with(".o")) && !arg.starts_with('-') {
            println!("cargo::rerun-if-changed={arg}");
        }
        println!("cargo::rustc-link-arg-bins={arg}");
    }
    println!("cargo::rustc-cfg=slean_leanchecker_linked");
}
