//! spec 014 FR16: `leanchecker` without `--fresh` on the toolchain's own library.

use std::path::PathBuf;

/// The library of `cargo xtask slean`'s toolchain, when it is built.
fn library() -> Option<PathBuf> {
    let lib =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/slean-toolchain/lib/lean");
    lib.join("Init.olean").exists().then_some(lib)
}

/// spec 014 FR16: without `--fresh`, only the targets' constants (and the copies of the theorems
/// several modules declare) are decoded before the checks, the others when a check names one, and
/// the fast kernel accepts the module, as the reference does.
#[test]
fn only_the_targets_constants_are_decoded_before_the_checks() {
    let Some(lib) = library() else {
        eprintln!("skipped: no target/slean-toolchain (`cargo xtask slean`)");
        return;
    };
    let target: Vec<String> = ["Init", "Data", "List", "Lemmas"]
        .map(String::from)
        .to_vec();
    let c =
        slean_frontend::leanchecker::fast::check(&[lib], &[target], false, 4).expect("accepted");
    assert!(c.records > 100, "{c:?}");
    assert!(c.decoded.0 * 4 < c.decoded.1, "{c:?}");
}
