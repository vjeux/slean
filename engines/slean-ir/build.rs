//! Exports the symbols object code calls by name.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    // Object code (`slean-ir aot`, then `run --dynlib`) calls `slean_ir_throw`,
    // `slean_ir_rt_stack_escape` and `slean_ir_add_heartbeats`, which the `slean-ir` binary
    // references and exports; so does a shim the tests load (spec 015 FR18); and the interpreter's
    // stub closures' code is exported as in `lean` (spec 003 FR14 test).
    let exports = [
        ("bins", "slean_ir_throw"),
        ("bins", "slean_ir_rt_stack_escape"),
        ("bins", "slean_ir_add_heartbeats"),
        ("tests", "slean_ir_throw"),
        ("tests", "slean_ir_rt_stack_escape"),
        ("tests", "slean_ir_add_heartbeats"),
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
