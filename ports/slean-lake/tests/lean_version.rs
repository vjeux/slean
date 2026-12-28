//! spec 031 FR11, FR111: `lean --version`'s line is kept with the workspace's plan, after the lean
//! binary's identity, so a cold `lake build` starts no `lean` for it once known, and a changed
//! binary is asked again.

use slean_lake::toolchain::{lean_version_line, version_cache_file, version_key};

// The C entries slean-lake's ports reach, defined by the crates the `slean` binary links.
use slean_cadical as _;
use slean_init as _;
use slean_ir_capi as _;
use slean_lean_capi as _;

/// spec 031 FR111: a known line answers without starting the binary (the fake `lean` here is not
/// even executable); a changed binary (another size and modification time) has another identity,
/// so it is asked again (and fails here, not being executable); and the file lives in the
/// workspace's `.lake/config/`, beside the plan.
#[test]
fn the_version_line_is_kept_with_the_plan_by_the_binary_identity() {
    let dir = std::env::temp_dir().join(format!("slean-lean-version-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join(".lake")).unwrap();
    let lean = dir.join("lean");
    std::fs::write(&lean, "not a binary").unwrap();
    let cache = version_cache_file(&dir);
    assert_eq!(cache, dir.join(".lake/config/slean-plan.toolchain"));
    std::fs::create_dir_all(cache.parent().unwrap()).unwrap();
    let line = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b, Release)\n";
    let key = version_key(&lean).expect("an identity for an existing file");
    std::fs::write(&cache, format!("{key}\n{line}")).unwrap();
    assert_eq!(lean_version_line(&lean, Some(&cache)).unwrap(), line);
    // A rebuilt binary at the same path: another identity, so `lean` runs again.
    std::thread::sleep(std::time::Duration::from_millis(20));
    std::fs::write(&lean, "another binary, another size").unwrap();
    assert_ne!(version_key(&lean).unwrap(), key);
    assert!(lean_version_line(&lean, Some(&cache)).is_err());
    // Without a cache file nothing is kept.
    assert!(lean_version_line(&lean, None).is_err());
    let _ = std::fs::remove_dir_all(&dir);
}
