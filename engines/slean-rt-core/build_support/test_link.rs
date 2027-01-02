// spec 004 FR54: the link of every binary of a crate below the `slean` binary (its unit and
// integration tests, a development tool), `include!`d by its build script: such a crate ships no
// binary (`slean` is the one, spec 004 FR26). Such a binary links the crate's own
// dependencies only: the module initializers pure Rust needs none of are PROVIDEd as
// slean-rt-core's no-op, as slean-cli's build script PROVIDEs them for the binary
// (ports/slean-init/gen/noop-initializers.txt), and each function only the binary defines
// (`BINARY_ONLY`: its definer is a crate above the one tested, or a feature only the binary turns
// on) as slean-rt-core's `slean_link_trap`, which aborts when called. A PROVIDE defines a symbol
// only where nothing else does: a test that links the definer calls the real function. Linux
// only (a linker script); elsewhere nothing changes.

/// The functions only the `slean` binary defines, each with its definer.
const BINARY_ONLY: &[&str] = &[
    // slean-rt-core's `lean-lib` (the binary's `slean-runtime` feature): by its name in C, and by slean's own (spec 010 FR25).
    "lean_profileit",
    "lean_profileit$slean",
    // slean-frontend (src/cpp).
    "lean_instantiate_expr_mvars",
    "lean_instantiate_level_mvars",
    "lean_get_internal_linker_flags",
    "lean_get_leanc_extra_flags",
    "lean_get_leanc_internal_flags",
    "lean_get_linker_flags",
    // slean-ir-capi.
    "lean_eval_const",
    "lean_run_init",
    "lean_run_mod_init_core",
    "slean_init_ran",
    "slean_is_own_library",
    "slean_late_modules",
    "slean_library_has",
    "slean_library_init",
    "slean_run_init_of",
    "slean_run_mod_init",
    "slean_library_load",
    "slean_literal_const",
    "lean_dynlib_load",
    "lean_dynlib_get",
    "lean_dynlib_symbol_run_as_init",
];

/// Writes the linker script to OUT_DIR and passes it to every link of the crate's targets (unit
/// tests included, which no narrower instruction reaches). `root` is the repository's root,
/// relative to the crate's manifest directory.
fn test_link(root: &str) {
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("linux") {
        return;
    }
    let manifest = std::path::PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let list = manifest
        .join(root)
        .join("ports/slean-init/gen/noop-initializers.txt");
    println!("cargo::rerun-if-changed={}", list.display());
    let mut script = String::new();
    for s in std::fs::read_to_string(&list)
        .unwrap_or_default()
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        script.push_str(&format!("PROVIDE({s} = slean_noop_module_initializer);\n"));
    }
    // (a test sets up what it needs itself)
    script.push_str("PROVIDE(slean_library_setup = slean_noop_module_initializer);\n");
    for s in BINARY_ONLY {
        script.push_str(&format!("PROVIDE({s} = slean_link_trap);\n"));
    }
    let ld = std::path::PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("test-link.ld");
    std::fs::write(&ld, script).unwrap();
    // Both targets live in slean-rt-core's rlib, which nothing else references by name.
    println!("cargo::rustc-link-arg=-Wl,-u,slean_noop_module_initializer");
    println!("cargo::rustc-link-arg=-Wl,-u,slean_link_trap");
    println!("cargo::rustc-link-arg={}", ld.display());
}
