//! The tests' closures point at functions the test binary exports (`l_…`, as compiled Lean code
//! does in `lean`), which spec 003 FR14 requires of an image's closures: export those (only those,
//! so the linker still drops the code the tests do not link).
fn main() {
    println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=l_slean_image_test_*");
}
