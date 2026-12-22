//! Embeds the slean-ir version (`SLEAN_INTERNAL_IR_COMMIT`: a hash of this crate's sources), recorded in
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
    println!(
        "cargo:rustc-env=SLEAN_INTERNAL_IR_COMMIT={:016x}",
        h.finish()
    );
    println!("cargo:rerun-if-changed=src");
    println!("cargo:rerun-if-changed=build.rs");
    // Object code (`slean-ir aot`, then `run --dynlib`) calls `slean_ir_throw`, `slean_aot_resolve`,
    // `slean_ir_rt_stack_escape`, `slean_ir_add_heartbeats`, `slean_aot_session_const` and
    // `slean_aot_sessions`, which the `slean-ir` binary references and exports; so does a shim the
    // tests load (spec 015 FR18), and an object they load what it tells of (spec 017 FR72); and the
    // interpreter's stub closures' code is exported as in `lean` (spec 003 FR14 test).
    let exports = [
        ("bins", "slean_ir_throw"),
        ("bins", "slean_aot_resolve"),
        ("bins", "slean_ir_rt_stack_escape"),
        ("bins", "slean_ir_add_heartbeats"),
        ("bins", "slean_aot_session_const"),
        ("bins", "slean_aot_sessions"),
        ("tests", "slean_ir_throw"),
        ("tests", "slean_aot_resolve"),
        ("tests", "slean_ir_rt_stack_escape"),
        ("tests", "slean_ir_add_heartbeats"),
        ("tests", "slean_aot_session_const"),
        ("tests", "slean_aot_sessions"),
        ("tests", "slean_ir_field_read"),
        ("tests", "l_slean_ir_stub_*"),
    ];
    // A Mach-O executable exports its global symbols already (and ld64's -exported_symbol fails a
    // binary that lacks one).
    if std::env::var("CARGO_CFG_TARGET_VENDOR").as_deref() == Ok("apple") {
        return;
    }
    for (kind, sym) in exports {
        println!("cargo:rustc-link-arg-{kind}=-Wl,--export-dynamic-symbol={sym}");
    }
}
