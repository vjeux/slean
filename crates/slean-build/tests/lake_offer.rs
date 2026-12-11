//! The loader bridge's protocol (spec 031 FR14, lean-patches/0071), against a stand-in for
//! Lake's side (`src/bin/slean-fake-lake.rs`): a described workspace gets a verdict, and either
//! slean builds (Lake exits with 254) or Lake runs the command, whose exit code is the result; a
//! workspace Lake does not describe is Lake's run alone.

use slean_build::lake::offer::{Offer, offer_with};
use std::path::{Path, PathBuf};

fn fake() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_slean-fake-lake"))
}

fn args(a: &[&str]) -> Vec<String> {
    a.iter().map(|s| s.to_string()).collect()
}

fn workspace(tag: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("slean-offer-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("lakefile.toml"),
        "name = \"offered\"\n\n[[lean_lib]]\nname = \"Foo\"\n",
    )
    .unwrap();
    std::fs::canonicalize(root).unwrap()
}

fn described(root: &Path) -> slean_build::lake::offer::Pending {
    let a = args(&["describe", root.to_str().unwrap()]);
    match offer_with(&fake(), &a).unwrap() {
        Offer::Described(p) => p,
        Offer::Ran(code) => panic!("not described (exit {code})"),
    }
}

/// spec 031 FR14: the native verdict: Lake exits with 254 and the description carries each
/// package's configuration by its directory.
#[test]
fn described_workspaces_build_natively_on_the_verdict() {
    let root = workspace("native");
    let p = described(&root);
    assert_eq!(p.description.root, root);
    assert!(p.description.configs[&root].contains("name = \"offered\""));
    assert!(p.description.header.is_none());
    assert_eq!(p.native(), Ok(()));
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR14: any other verdict: Lake runs the command; its exit code is the result.
#[test]
fn lake_runs_what_slean_does_not_build() {
    let root = workspace("lake");
    assert_eq!(described(&root).lake_runs(), 7);
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR14: a workspace Lake does not describe: its run is the result.
#[test]
fn undescribed_workspaces_are_lakes_run() {
    match offer_with(&fake(), &args(&["exit", "5"])).unwrap() {
        Offer::Ran(code) => assert_eq!(code, 5),
        Offer::Described(_) => panic!("described"),
    }
}
