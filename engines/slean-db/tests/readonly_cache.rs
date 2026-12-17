//! spec 017 FR49: a region cache directory that exists but cannot be written (a read-only mount of a
//! pre-filled cache, a sandbox) is read, and not filled: a module it lacks is decoded in memory.

use slean_db::native::{STORE_FILE, cache_root, ensure_cached, find_in_store, module_files};
use slean_db::values;
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use std::os::unix::fs::PermissionsExt;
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

/// spec 017 FR49: with the cache directory there but read-only, a module its store holds and the
/// cache lacks is not filled (`ensure_cached` answers `None`, nothing is written there, and it
/// answers `None` again without trying) and its files are decoded in memory. (A fill tried first
/// decoded the store's segment to write entries it could not.)
#[test]
fn a_read_only_cache_is_read_and_not_filled() {
    let tmp = std::env::temp_dir().join(format!("slean-db-readonly-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let regions = tmp.join("cache").join("slean").join("regions");
    std::fs::create_dir_all(&regions).unwrap();
    std::fs::set_permissions(&regions, std::fs::Permissions::from_mode(0o555)).unwrap();
    // SAFETY: this test file's only test, which sets the variable before anything reads it.
    unsafe {
        std::env::set_var("XDG_CACHE_HOME", tmp.join("cache"));
    }
    assert_eq!(cache_root().map(|p| p.as_path()), Some(regions.as_path()));
    let dir = tmp.join("lib");
    std::fs::create_dir_all(&dir).unwrap();
    let closure =
        open_closure(&SearchPath::new(vec![lib_lean()]), &[mod_name("Init.Core")]).unwrap();
    let store = values::to_file(values::encode(&closure).unwrap()).unwrap();
    std::fs::write(dir.join(STORE_FILE), store).unwrap();
    let search = || vec![dir.clone()];
    let held = find_in_store(&dir, "Init.Core", &search).expect("held by the store");
    assert!(ensure_cached(&held, "Init.Core", &search).is_none());
    assert!(ensure_cached(&held, "Init.Prelude", &search).is_none());
    assert_eq!(
        std::fs::read_dir(&regions).unwrap().count(),
        0,
        "nothing written"
    );
    let files = module_files(&held, "Init.Core", &search).unwrap();
    assert!(files.iter().any(|(s, b)| *s == ".olean" && !b.is_empty()));
    std::fs::set_permissions(&regions, std::fs::Permissions::from_mode(0o755)).unwrap();
    let _ = std::fs::remove_dir_all(&tmp);
}
