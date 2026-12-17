//! spec 017 FR49: a region cache that cannot be made (a read-only or missing home, a sandbox) is no
//! cache: a store's modules are decoded in memory, not filled again for each module read.

use slean_db::native::{STORE_FILE, cache_root, ensure_cached, find_in_store, module_files};
use slean_db::values;
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use std::path::PathBuf;

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

/// spec 017 FR49: with a cache directory that cannot be created, there is no region cache: a held
/// module is not cached (`ensure_cached` answers `None` at once, nothing filled) and its files are
/// decoded in memory (a store-only toolchain under `HOME=/nonexistent` spun at 600% CPU, each
/// module read decoding the store to fill entries it could not write).
#[test]
fn an_unwritable_cache_is_no_cache() {
    // SAFETY: this test file's only test, which sets the variable before anything reads it.
    unsafe {
        std::env::set_var("XDG_CACHE_HOME", "/proc/slean-no-such-dir");
    }
    assert!(
        cache_root().is_none(),
        "a cache directory that cannot be made"
    );
    let tmp = std::env::temp_dir().join(format!("slean-db-unwritable-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let dir = tmp.join("lib");
    std::fs::create_dir_all(&dir).unwrap();
    let closure =
        open_closure(&SearchPath::new(vec![lib_lean()]), &[mod_name("Init.Core")]).unwrap();
    let store = values::to_file(values::encode(&closure).unwrap()).unwrap();
    std::fs::write(dir.join(STORE_FILE), store).unwrap();
    let search = || vec![dir.clone()];
    let held = find_in_store(&dir, "Init.Core", &search).expect("held by the store");
    let t = std::time::Instant::now();
    for _ in 0..3 {
        assert!(ensure_cached(&held, "Init.Core", &search).is_none());
    }
    let files = module_files(&held, "Init.Core", &search).unwrap();
    assert!(files.iter().any(|(s, b)| *s == ".olean" && !b.is_empty()));
    assert!(
        t.elapsed() < std::time::Duration::from_secs(30),
        "no fill attempted: {:?}",
        t.elapsed()
    );
    let _ = std::fs::remove_dir_all(&tmp);
}
