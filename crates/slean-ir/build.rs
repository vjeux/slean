//! Embeds the slean-ir version (`SLEAN_IR_COMMIT`: a hash of this crate's sources), recorded in
//! the traces of ahead-of-time objects as the slean-ir version that produced them.
//!
//! It was the checked-out git commit, which rebuilt slean-ir, and every port crate above it,
//! after each commit anywhere in the tree. In a worktree, where `.git` is a file, the watched
//! `.git/HEAD` never existed, so the script reran on every build (oracle, Dec 10: a no-change
//! `cargo xtask slean` recompiled 30 crates). A small interface fix in IR's crate.

use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            sources(&p, out);
        } else {
            out.push(p);
        }
    }
}

fn main() {
    let mut files = vec![];
    sources(Path::new("src"), &mut files);
    files.sort();
    let mut h = std::collections::hash_map::DefaultHasher::new();
    for f in &files {
        f.hash(&mut h);
        std::fs::read(f).unwrap_or_default().hash(&mut h);
    }
    println!("cargo:rustc-env=SLEAN_IR_COMMIT={:016x}", h.finish());
    println!("cargo:rerun-if-changed=src");
    println!("cargo:rerun-if-changed=build.rs");
    // Object code (`slean-ir aot`, then `run --dynlib`) calls `slean_ir_throw` and
    // `slean_aot_resolve`, which the `slean-ir` binary references and exports.
    println!("cargo:rustc-link-arg-bins=-Wl,--export-dynamic-symbol=slean_ir_throw");
    println!("cargo:rustc-link-arg-bins=-Wl,--export-dynamic-symbol=slean_aot_resolve");
    // And a shim the tests load (spec 015 FR18).
    println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=slean_ir_throw");
    println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=slean_aot_resolve");
    // The interpreter's stub closures' code, exported as in `lean` (spec 003 FR14 test).
    println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=l_slean_ir_stub_*");
}
