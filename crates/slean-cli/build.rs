//! Links the `slean` binary against Lean's frontend when `SLEAN_INTERNAL_LINK_ARGS` names the link
//! arguments file written by `cargo xtask stdlib` (Lean's generated C compiled against slean's
//! `lean.h`, plus the C++ parts not yet replaced). Without it, `slean` is built without the
//! frontend, which keeps `cargo build` and CI fast and free of the Lean build.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(slean_linked)");
    println!("cargo::rerun-if-env-changed=SLEAN_INTERNAL_LINK_ARGS");
    println!("cargo::rerun-if-env-changed=CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_LINKER");
    println!("cargo::rerun-if-env-changed=CC_x86_64_pc_windows_gnullvm");
    // spec 035 FR11: on Windows gnullvm with an external LLVM-MinGW toolchain, put its
    // `x86_64-w64-mingw32/lib` ahead of rustc's bundled mingw libs so `crt2.o` and `libmingw32.a`
    // come from the same mingw-w64 release (matching `__xp_a`/`__xp_z` CRT markers).
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("windows")
        && std::env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("gnu")
        && let Some(cc) = std::env::var_os("CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_LINKER")
            .or_else(|| std::env::var_os("CC_x86_64_pc_windows_gnullvm"))
    {
        let p = std::path::Path::new(&cc);
        if let Some(lib) = p
            .parent()
            .and_then(|b| b.parent())
            .map(|root| root.join("x86_64-w64-mingw32/lib"))
            .filter(|d| d.join("libmingw32.a").is_file())
        {
            println!("cargo::rustc-link-search=native={}", lib.display());
        }
    }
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
