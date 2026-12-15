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

/// The runs of the stand-in in `root`, in order.
fn runs(root: &Path) -> Vec<String> {
    std::fs::read_to_string(root.join("runs"))
        .unwrap_or_default()
        .lines()
        .map(str::to_string)
        .collect()
}

/// spec 031 FR26: a recorded description whose inputs are unchanged is offered with no child: the
/// native verdict starts nothing, and Lake's own run starts the describing child (never a plain
/// `lake`, which would be the same native path again, offered the same record, without end); a
/// changed configuration file starts the describing child again.
#[test]
fn recorded_descriptions_need_no_child() {
    use slean_build::lake::offer::offer_cached_in;
    let root = workspace("cached");
    std::fs::write(root.join("lakefile.lean"), "package offered").unwrap();
    std::fs::create_dir_all(root.join(".lake")).unwrap();
    std::fs::write(root.join(".lake/lakefile.olean"), "olean").unwrap();
    std::fs::write(root.join(".lake/lakefile.olean.trace"), "trace").unwrap();
    let sysroot = root.join("sysroot");
    std::fs::create_dir_all(sysroot.join("bin")).unwrap();
    std::fs::write(sysroot.join("bin/lean"), "lean").unwrap();
    let a = args(&["describe", root.to_str().unwrap()]);
    let records = root.join("records");
    let offer = || match offer_cached_in(&fake(), &a, &root, &sysroot, Some(&records)).unwrap() {
        Offer::Described(p) => p,
        Offer::Ran(code) => panic!("not described (exit {code})"),
    };
    assert_eq!(offer().native(), Ok(()));
    assert_eq!(runs(&root), ["describe"]);
    let p = offer();
    assert!(p.description.configs[&root].contains("name = \"offered\""));
    assert_eq!(p.native(), Ok(()));
    assert_eq!(runs(&root), ["describe"]);
    assert_eq!(offer().lake_runs(), 7);
    assert_eq!(runs(&root), ["describe", "describe"]);
    std::fs::write(root.join("lakefile.lean"), "package offered2").unwrap();
    assert_eq!(offer().native(), Ok(()));
    assert_eq!(runs(&root), ["describe", "describe", "describe"]);
    let _ = std::fs::remove_dir_all(&root);
}
