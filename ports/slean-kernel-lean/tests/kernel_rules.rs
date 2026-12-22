//! The rules of the kernel that supported Lean versions have differently (spec 036 FR12): a Lean file for each,
//! with the answers of every version, the same on `main` and on every version branch.

use std::path::Path;

const RULES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/kernel_rules");

/// spec 036 FR12: slean's kernel has each rule as the Lean release of its branch, in a declaration's check and
/// inside an inductive type's block: a merge of `main` once put v4.36's rules back into v4.37's branch
/// (GitHub #22, #25, #33).
#[test]
fn the_kernel_has_the_rules_of_its_lean_version() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    slean_test_env::versions::answers_as_its_release(Path::new(RULES), &toolchain.join("bin/lean"));
}

/// spec 036 FR12: the answers recorded for this branch's release are its stock Lean's.
#[test]
fn the_answers_recorded_are_stock_leans() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    slean_test_env::versions::answers_as_its_release(Path::new(RULES), &stock.join("bin/lean"));
}

/// spec 036 FR12: every rule's file has the answers of the same releases, each release's once, and two releases
/// at least answer it differently.
#[test]
fn every_rule_has_the_answers_of_every_release() {
    slean_test_env::versions::has_every_release_s_answers(Path::new(RULES));
}
