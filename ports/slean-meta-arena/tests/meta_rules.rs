//! Rules of `Meta` that supported Lean versions have differently (spec 036 FR11), as Lean files with the answers of
//! every version, the same on `main` and on every version branch.

use std::path::Path;

const RULES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/meta_rules");

/// spec 036 FR11: slean's `Meta` has each rule as the Lean release of its branch, whichever of its two engines
/// answers: v4.37's branch had these in one, and the other, which answers first, kept v4.36's.
#[test]
fn meta_has_the_rules_of_its_lean_version() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    slean_test_env::versions::answers_as_its_release(Path::new(RULES), &toolchain.join("bin/lean"));
}

/// spec 036 FR11: the answers recorded for this branch's release are its stock Lean's.
#[test]
fn the_answers_recorded_are_stock_leans() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    slean_test_env::versions::answers_as_its_release(Path::new(RULES), &stock.join("bin/lean"));
}

/// spec 036 FR11: every rule's file has the answers of the same releases, each release's once, and two releases
/// at least answer it differently.
#[test]
fn every_rule_has_the_answers_of_every_release() {
    slean_test_env::versions::has_every_release_s_answers(Path::new(RULES));
}
