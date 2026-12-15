//! The tests' closures point at functions the test binary exports (`l_…`, as compiled Lean code
//! does in `lean`), which spec 003 FR14 requires of an image's closures: export those (only those,
//! so the linker still drops the code the tests do not link).
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    // ld64 spells GNU ld's `--export-dynamic-symbol=X` `-exported_symbol _X` (Mach-O C names start
    // with an underscore; perf-db's macOS run).
    if std::env::var("CARGO_CFG_TARGET_VENDOR").is_ok_and(|v| v == "apple") {
        println!("cargo:rustc-link-arg-tests=-Wl,-exported_symbol,_l_slean_image_test_*");
    } else {
        println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=l_slean_image_test_*");
    }
}
