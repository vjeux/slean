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

/// spec 014 FR106: of 6,000 pairs of universe levels made at random, written as only a metaprogram writes them, the kernel says as stock
/// Lean's does which are one, and which are at least the other: also where that depends on the names of their parameters, whichever of
/// them this process met first.
#[test]
fn universe_levels_are_equal_where_leans_are() {
    let (Some(slean), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/levels.lean");
    let [ours, theirs] = [slean, stock].map(|toolchain| {
        let mut lean = std::process::Command::new(toolchain.join("bin/lean"));
        let out = lean.arg(file).env("SLEAN_PROOF_CACHE", "0").output();
        let out = String::from_utf8(out.expect("run").stdout).expect("text");
        assert!(out.lines().map(str::len).eq([6000; 2]), "{out}");
        out
    });
    let differ = |(ours, theirs): (&str, &str)| {
        let pairs = ours.bytes().zip(theirs.bytes()).enumerate();
        let differ = pairs.filter(|(_, (a, b))| a != b).map(|(i, _)| i);
        (differ.collect::<Vec<_>>(), theirs.matches('1').count())
    };
    for (differ, yes) in ours.lines().zip(theirs.lines()).map(differ) {
        assert!(differ.is_empty(), "the pairs {differ:?}");
        assert!((1000..5000).contains(&yes), "{yes}");
    }
}

/// spec 036 FR12: every rule's file has the answers of the same releases, each release's once, and two releases
/// at least answer it differently.
#[test]
fn every_rule_has_the_answers_of_every_release() {
    slean_test_env::versions::has_every_release_s_answers(Path::new(RULES));
}
