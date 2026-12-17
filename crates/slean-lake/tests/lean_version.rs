//! spec 031 FR19: `lean --version`'s line is kept by the lean binary's identity, so a cold
//! `lake build` starts no `lean` for it once known, and a changed binary is asked again.

#[allow(dead_code)]
#[path = "../src/toolchain.rs"]
mod toolchain;

use toolchain::{lean_version_line, version_cache_entry};

/// spec 031 FR19: a known entry answers without starting the binary (the fake `lean` here is
/// not even executable), and a changed binary (another size and modification time) has another
/// entry, so it is asked again (and fails here, not being executable).
#[test]
fn the_version_line_is_kept_by_the_binary_identity() {
    let dir = std::env::temp_dir().join(format!("slean-lean-version-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let lean = dir.join("lean");
    std::fs::write(&lean, "not a binary").unwrap();
    let cache = dir.join("cache");
    std::fs::create_dir_all(&cache).unwrap();
    let line = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b, Release)\n";
    let entry = version_cache_entry(&lean, &cache).expect("an entry for an existing file");
    std::fs::write(&entry, line).unwrap();
    assert_eq!(lean_version_line(&lean, Some(&cache)).unwrap(), line);
    // A rebuilt binary at the same path: another entry, so `lean` runs again.
    std::thread::sleep(std::time::Duration::from_millis(20));
    std::fs::write(&lean, "another binary, another size").unwrap();
    let changed = version_cache_entry(&lean, &cache).unwrap();
    assert_ne!(changed, entry);
    assert!(lean_version_line(&lean, Some(&cache)).is_err());
    // Without a cache directory nothing is kept.
    assert!(lean_version_line(&lean, None).is_err());
    let _ = std::fs::remove_dir_all(&dir);
}
