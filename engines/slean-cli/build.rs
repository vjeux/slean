//! Links the `slean` binary. When `SLEAN_INTERNAL_LINK_ARGS` names the link arguments file `cargo
//! xtask slean` writes (the pure-Rust link flags, the no-op initializers, the gate profile's traps,
//! Windows' symbol table), it links those; without it, the default version links the whole
//! pure-Rust binary by itself (spec 002 FR28/FR29: `cargo build --release -p slean-cli`), with no
//! compiled Lean code at all.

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
    // spec 010 FR67: the C library's math functions ahead of Rust's libraries, whose
    // `compiler_builtins` defines some of them too (`cbrt`, `floor`, ...): a linker takes a function
    // from the first library that has it. main.rs refers to one, so that a linker that drops a
    // library nothing refers to yet (`--as-needed`) keeps this one.
    if matches!(
        std::env::var("CARGO_CFG_TARGET_OS").as_deref(),
        Ok("linux" | "macos")
    ) {
        println!("cargo::rustc-link-lib=m");
    }
    let Ok(path) = std::env::var("SLEAN_INTERNAL_LINK_ARGS") else {
        pure_rust_link();
        return;
    };
    println!("cargo::rerun-if-changed={path}");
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

/// spec 002 FR28/FR29: with no link arguments from `xtask slean`, the default Lean version links
/// the whole pure-Rust binary by itself (`cargo build --release -p slean-cli --features
/// slean-runtime`): no compiled Lean
/// code at all, the system libraries, the executable's symbols exported (found by `dlsym`, spec
/// 002 FR22), and on Linux the initializers pure Rust needs none of PROVIDEd as a no-op
/// (`slean_noop_module_initializer`, ports/slean-init/gen/noop-initializers.txt). A non-default
/// version still links its version's unported modules, and Windows its symbol table, both
/// through `xtask slean`.
fn pure_rust_link() {
    println!("cargo::rerun-if-env-changed=DEP_SLEAN_VERSION_LEAN_MINOR");
    let minor = std::env::var("DEP_SLEAN_VERSION_LEAN_MINOR").unwrap_or_else(|_| "36".into());
    // slean-rt is the runtime (`--features slean-runtime`, which `xtask slean` builds with).
    if minor != "36" || std::env::var_os("CARGO_FEATURE_SLEAN_RUNTIME").is_none() {
        return;
    }
    let args: &[&str] = match std::env::var("CARGO_CFG_TARGET_OS").as_deref() {
        Ok("linux") => &["-ldl", "-lm", "-lpthread", "-rdynamic"],
        Ok("macos") => &[
            "-lm",
            "-lpthread",
            "-Wl,-dead_strip_dylibs",
            "-Wl,-export_dynamic",
        ],
        _ => return,
    };
    for a in args {
        println!("cargo::rustc-link-arg-bins={a}");
    }
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        let manifest = std::path::PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
        let list = manifest.join("../../ports/slean-init/gen/noop-initializers.txt");
        println!("cargo::rerun-if-changed={}", list.display());
        let script: String = std::fs::read_to_string(&list)
            .unwrap_or_default()
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(|s| format!("PROVIDE({s} = slean_noop_module_initializer);\n"))
            .collect();
        let ld = std::path::PathBuf::from(std::env::var("OUT_DIR").unwrap())
            .join("noop-initializers.ld");
        std::fs::write(&ld, script).unwrap();
        // The no-op lives in slean-rt-core's rlib, which nothing else references by that name.
        println!("cargo::rustc-link-arg-bins=-Wl,-u,slean_noop_module_initializer");
        println!("cargo::rustc-link-arg-bins={}", ld.display());
    }
    println!("cargo::rustc-cfg=slean_linked");
}
