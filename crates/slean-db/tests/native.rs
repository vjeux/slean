//! spec 038 FR3: slean's Rust readers of module files (`slean_olean::closure`, through
//! `slean_db::native::search_path`) find modules held in a directory's store and in a module's own
//! `.slean`, as `lean` does, and read them from the region cache, their files the `.olean` files
//! byte for byte.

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

/// spec 038 FR3: `Init.Prelude` from a directory's `.store.slean`, `Init.Coe` from its own
/// `Init/Coe.slean`: `open_closure` finds both, from the region cache, their files the stock
/// toolchain's byte for byte; the cache entries are written once.
#[test]
fn rust_readers_find_modules_held_natively() {
    let tmp = std::env::temp_dir().join(format!("slean-db-native-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let home = tmp.join("cache-home");
    let (dir, cache) = (
        tmp.join("lib"),
        slean_config::cache_dir_in(&home, "regions"),
    );
    std::fs::create_dir_all(dir.join("Init")).unwrap();
    // SAFETY: this test file's only test, which sets the variable before anything reads it.
    unsafe { std::env::set_var("XDG_CACHE_HOME", &home) };
    let stock = SearchPath::new(vec![lib_lean()]);
    let closure = open_closure(&stock, &[mod_name("Init.Coe")]).unwrap();
    let names: Vec<String> = closure.iter().map(|m| m.name.join(".")).collect();
    assert_eq!(names, ["Init.Prelude", "Init.Coe"]);
    // The store holds Init.Prelude alone; Init.Coe is its own file.
    let store = values::to_file(values::encode(&closure[..1]).unwrap()).unwrap();
    std::fs::write(dir.join(slean_db::native::STORE_FILE), store).unwrap();
    let own = values::to_file(values::encode(&closure[1..]).unwrap()).unwrap();
    std::fs::write(dir.join("Init/Coe.slean"), own).unwrap();

    let native = slean_db::native::search_path(vec![dir.clone()]);
    let found = open_closure(&native, &[mod_name("Init.Coe")]).unwrap();
    let names: Vec<String> = found.iter().map(|m| m.name.join(".")).collect();
    assert_eq!(names, ["Init.Prelude", "Init.Coe"]);
    for (m, orig) in found.iter().zip(&closure) {
        assert!(m.path.starts_with(&cache), "{}", m.path.display());
        // A cache entry is one content-addressed archive of the module's parts (spec 038 DEC-2).
        assert_eq!(
            std::fs::read_dir(m.path.parent().unwrap()).unwrap().count(),
            1,
            "{}",
            m.path.display()
        );
        for ext in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            let (a, b) = (m.path.with_extension(ext), orig.path.with_extension(ext));
            assert_eq!(
                slean_olean::archive::read_content_addressed(&a),
                std::fs::read(&b).ok(),
                "{} vs {}",
                a.display(),
                b.display()
            );
        }
    }
    // Read again: the same cache entries, nothing written.
    let entries = std::fs::read_dir(&cache).unwrap().count();
    let again = open_closure(&native, &[mod_name("Init.Coe")]).unwrap();
    assert_eq!(again[1].path, found[1].path);
    assert_eq!(std::fs::read_dir(&cache).unwrap().count(), entries);
    // A module neither held natively nor as `.olean` files is not found.
    assert!(open_closure(&native, &[mod_name("Init.Nope")]).is_err());
    let _ = std::fs::remove_dir_all(&tmp);
}

/// spec 038 FR6: slean's machine-local caches share one root: the proof-term cache's directory is
/// the region cache's sibling (both under `slean/` of the user's cache directory).
#[test]
fn caches_share_one_root() {
    let (regions, proofs) = (
        slean_db::native::cache_dir("regions"),
        slean_db::native::cache_dir("proofs"),
    );
    if let (Some(r), Some(p)) = (regions, proofs) {
        assert!(r.ends_with("slean/regions") && p.ends_with("slean/proofs"));
        assert_eq!(r.parent(), p.parent());
    }
}
