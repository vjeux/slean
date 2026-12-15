//! spec 038 FR1 (DEC-2's region cache): a store fills the region cache in a process of its own.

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

/// spec 038 FR1 (DEC-2's region cache, filled by a store's installer): `native::fill_cache`
/// writes every module of a store into the cache, one content-addressed archive each, and writes
/// nothing the second time (the archives' files are the stock toolchain's byte for byte:
/// `rust_readers_find_modules_held_natively`).
#[test]
fn a_store_fills_the_region_cache_once() {
    let tmp = std::env::temp_dir().join(format!("slean-db-fill-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    // A cache home of the test's own: its region cache and its record of validated files.
    let home = tmp.join("cache-home");
    let (dir, cache) = (
        tmp.join("lib"),
        slean_config::cache_dir_in(&home, "regions"),
    );
    std::fs::create_dir_all(&dir).unwrap();
    // SAFETY: this test file's only test, which sets the variable before anything reads it.
    unsafe {
        std::env::set_var("XDG_CACHE_HOME", &home);
    }
    let closure =
        open_closure(&SearchPath::new(vec![lib_lean()]), &[mod_name("Init.Core")]).unwrap();
    let store = values::to_file(values::encode(&closure).unwrap()).unwrap();
    let path = dir.join(slean_db::native::STORE_FILE);
    std::fs::write(&path, store).unwrap();
    let search = || vec![dir.clone()];
    let fds = || std::fs::read_dir("/proc/self/fd").map_or(0, |d| d.count());
    let before = fds();
    let n = slean_db::native::fill_cache(&path, &search).unwrap();
    assert_eq!(n, closure.len());
    // spec 017 FR22: each entry recorded as validated by the process that wrote it, whichever it
    // is (an installer's included), one 128-byte entry a module's archive; and no file left open
    // for it (a cold `import Mathlib` ran out of descriptors under macOS's default limit of 256).
    // The record's shards' logs (`olean-validated-v<N>.NN` in the cache home's slean cache; spec
    // 017 FR22), their indexes left out.
    let logged: u64 = std::fs::read_dir(home.join("slean"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| {
            p.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                n.strip_prefix("olean-validated-v")
                    .and_then(|s| s.split_once('.'))
                    .is_some_and(|(_, s)| !s.ends_with("idx"))
            })
        })
        .map(|p| std::fs::metadata(&p).map_or(0, |m| m.len()))
        .sum();
    assert_eq!(logged, closure.len() as u64 * 128);
    if before > 0 {
        assert!(
            fds() < before + closure.len() / 2,
            "{} files open after writing {} entries, {before} before",
            fds(),
            closure.len()
        );
    }
    // The modules' entries, beside the store's fill lock.
    let entries: Vec<PathBuf> = std::fs::read_dir(&cache)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    assert_eq!(entries.len(), closure.len());
    for e in &entries {
        let names: Vec<String> = std::fs::read_dir(e)
            .unwrap()
            .map(|f| f.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(names, [".slean-regions"], "{}", e.display());
    }
    assert_eq!(slean_db::native::fill_cache(&path, &search).unwrap(), 0);
    // spec 038 FR7: an entry whose archive was cut short (a crash during a fill, written without
    // fsync) or left empty is not complete: the next fill writes it again, as it was.
    let archive = |e: &PathBuf| e.join(".slean-regions");
    let (cut, empty) = (&entries[0], &entries[1]);
    let (cut_bytes, empty_bytes) = (
        std::fs::read(archive(cut)).unwrap(),
        std::fs::read(archive(empty)).unwrap(),
    );
    std::fs::write(archive(cut), &cut_bytes[..cut_bytes.len() / 2]).unwrap();
    std::fs::write(archive(empty), b"").unwrap();
    assert_eq!(slean_db::native::fill_cache(&path, &search).unwrap(), 2);
    assert_eq!(std::fs::read(archive(cut)).unwrap(), cut_bytes);
    assert_eq!(std::fs::read(archive(empty)).unwrap(), empty_bytes);
    assert_eq!(slean_db::native::fill_cache(&path, &search).unwrap(), 0);
    // Lake's hashes of a module's parts, from the store's tables (spec 038 FR2).
    let held = slean_db::native::find(&dir, "Init.Core", &search).unwrap();
    let hashes = slean_db::native::part_hashes(&held, "Init.Core").unwrap();
    let olean = closure.last().unwrap().path.clone();
    assert_eq!(
        hashes.first(),
        Some(&(
            ".olean",
            slean_db::values::lake_hash(&std::fs::read(&olean).unwrap())
        ))
    );
    std::fs::remove_dir_all(&tmp).unwrap();
}
