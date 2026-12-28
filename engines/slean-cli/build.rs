//! Links the `slean` binary. When `SLEAN_INTERNAL_LINK_ARGS` names the link arguments file `cargo
//! xtask slean` writes (the pure-Rust link flags, the no-op initializers, the gate profile's traps,
//! Windows' symbol table), it links those; without it, cargo links the whole
//! pure-Rust binary by itself (spec 002 FR28/FR29: `cargo build --release -p slean-cli`), with no
//! compiled Lean code at all.

use pure_rust_link::{Linker, noop_initializer_args, noop_initializers, pure_rust_link_flags};
use std::path::{Path, PathBuf};

/// What the pure-Rust link needs, for this link and for `cargo xtask slean`'s.
mod pure_rust_link {
    include!("../slean-rt-core/build_support/pure_rust_link.rs");
}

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
        link_alone();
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

/// spec 002 FR28/FR29: with no link arguments from `xtask slean`, cargo links the whole pure-Rust
/// binary by itself (`cargo build --release -p slean-cli --features slean-runtime`): no compiled Lean
/// code at all, with the arguments that `xtask slean` would give it ([`pure_rust_link`]).
fn link_alone() {
    // slean-rt is the runtime (`--features slean-runtime`, which `xtask slean` builds with).
    if std::env::var_os("CARGO_FEATURE_SLEAN_RUNTIME").is_none() {
        return;
    }
    let of_cargo = |name: &str| std::env::var(name).unwrap_or_else(|e| panic!("{name}: {e}"));
    let list = Path::new(&of_cargo("CARGO_MANIFEST_DIR"))
        .join("../../ports/slean-init/gen/noop-initializers.txt");
    println!("cargo::rerun-if-changed={}", list.display());
    let out = PathBuf::from(of_cargo("OUT_DIR"));
    let Some(args) = pure_rust_link_args(&of_cargo("CARGO_CFG_TARGET_OS"), &list, &out) else {
        return;
    };
    for a in args {
        println!("cargo::rustc-link-arg-bins={a}");
    }
    println!("cargo::rustc-cfg=slean_linked");
}

/// What cargo's own link of `slean` for the system `os` needs, an argument each, with the initializers that `list` names, and `out` for what the arguments
/// name a file for: the system's libraries, the executable's symbols exported, and the initializers that pure Rust needs none of. None for Windows,
/// which links its symbol table, through `xtask slean`, and for a system that slean isn't built for.
pub(crate) fn pure_rust_link_args(os: &str, list: &Path, out: &Path) -> Option<Vec<String>> {
    let linker = Linker::of(os).filter(|l| *l != Linker::LldMingw)?;
    let names = std::fs::read_to_string(list).unwrap_or_else(|e| panic!("{}: {e}", list.display()));
    let none = noop_initializer_args(linker, &noop_initializers(&names), out);
    let none = none.unwrap_or_else(|e| panic!("{e}"));
    Some([pure_rust_link_flags(linker), none].concat())
}
