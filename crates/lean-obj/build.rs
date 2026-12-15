//! lean-obj's build script: its integration tests export `main` and tests/dynsym.rs's probe
//! symbols dynamically, as the slean binaries (linked with `-rdynamic`) export theirs, so that
//! `lean_obj::dynsym::lookup` can be compared with `dlsym` on them (spec 002 FR22). GNU linkers
//! only: Mach-O executables export their globals, and macOS has no GNU hash table to compare.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if std::env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "linux") {
        println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=main");
        println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=slean_dynsym_probe_*");
    }
}
