//! spec 004 FR54: this crate's test binaries link as the `slean` binary's crates do: what only the
//! binary defines (`lean_profileit`, slean-rt-core's `lean-lib` feature) is PROVIDEd.

include!("../../engines/slean-rt-core/build_support/test_link.rs");

fn main() {
    test_link("../..");
}
