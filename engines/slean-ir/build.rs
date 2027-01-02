//! Exports the symbols object code calls by name.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    // Object code (`slean-ir aot`) calls `slean_ir_throw` and `slean_ir_add_heartbeats`: the libraries that the tests load
    // find them here; and the interpreter's stub closures' code is exported as in `lean` (spec 003 FR14 test).
    let exports = [
        ("bins", "slean_ir_throw$slean"),
        ("bins", "slean_ir_add_heartbeats"),
        ("tests", "slean_ir_throw$slean"),
        ("tests", "slean_ir_add_heartbeats"),
        ("tests", "l_slean_ir_stub_*"),
        // (tests/libraries.rs: `main`, by which the program's own table of names is tried out, and a name that it hides)
        ("tests", "main"),
        ("tests", "initialize_SleanHiddenProbe"),
        ("tests", "l_SleanHiddenProbe_kept"),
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
