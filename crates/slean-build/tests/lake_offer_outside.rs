//! The loader bridge outside Lean's `main` (spec 031 FR35), where no loader is registered (this
//! test binary registers none): an offer that needs the loader, and a recorded description whose
//! decision needs Lake, send the native path into Lean's `main`; a recorded description that
//! slean builds needs nothing there.

use slean_build::lake::offer::{IN_LEAN, Offer, offer, offer_cached_in};

fn args(a: &[&str]) -> Vec<String> {
    a.iter().map(|s| s.to_string()).collect()
}

/// spec 031 FR35: with no loader registered, the offer is [`Offer::InLean`]; a recorded
/// description is still the offer, slean's build of it loads nothing, and a probe or Lake's run
/// of it goes into Lean's `main` (`IN_LEAN`, `None`).
#[test]
fn outside_lean_the_loader_is_inside_leans_main() {
    assert!(matches!(offer(&args(&["build"])), Offer::InLean));
    let root = std::env::temp_dir().join(format!("slean-offer-outside-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("sysroot/bin")).unwrap();
    std::fs::write(root.join("sysroot/bin/lean"), "lean").unwrap();
    std::fs::write(root.join("lakefile.lean"), "package outside").unwrap();
    std::fs::create_dir_all(root.join(".lake")).unwrap();
    std::fs::write(root.join(".lake/lakefile.olean"), "olean").unwrap();
    std::fs::write(root.join(".lake/lakefile.olean.trace"), "trace").unwrap();
    let root = std::fs::canonicalize(&root).unwrap();
    let records = root.join("records");
    let sysroot = root.join("sysroot");
    // No record yet: the loader is needed.
    let a = args(&["build"]);
    assert!(matches!(
        offer_cached_in(&a, &root, &sysroot, Some(&records)),
        Offer::InLean
    ));
    // A record of the same inputs (as a load inside Lean's `main` stores it).
    let key = slean_build::lake::describe_cache::key_in(&root, &sysroot, &records).unwrap();
    let text = serde_json::json!({
        "root": root,
        "packages": [{"dir": root, "configFile": root.join("lakefile.lean"), "toml": "name = \"outside\"\n"}],
        "header": null,
        "quiet": true,
    })
    .to_string();
    slean_build::lake::describe_cache::store(&key, &text);
    let recorded = || match offer_cached_in(&a, &root, &sysroot, Some(&records)) {
        Offer::Described(p) => p,
        _ => panic!("the record is the offer"),
    };
    drop(recorded());
    let mut p = recorded();
    let probed = p.probe(&[(root.clone(), "Outside".to_string())], true);
    assert_eq!(probed.err().as_deref(), Some(IN_LEAN));
    assert_eq!(p.lake_runs(), None);
    let _ = std::fs::remove_dir_all(&root);
}
