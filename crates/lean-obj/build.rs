//! lean-obj's build script: its integration tests export `main` and tests/dynsym.rs's probe
//! symbols dynamically, as the slean binaries (linked with `-rdynamic`) export theirs, so that
//! `lean_obj::dynsym::lookup` can be compared with `dlsym` on them (spec 002 FR22).

fn main() {
    println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=main");
    println!("cargo:rustc-link-arg-tests=-Wl,--export-dynamic-symbol=slean_dynsym_probe_*");
}
