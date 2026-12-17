//! spec 017 FR49: the stores a process keeps: a store replaced under it is opened afresh (its file
//! looked at again once a `RECHECK`), a module's own `.slean` is read afresh each time, and a
//! process keeps at most `MAX_STORES` stores, the least recently asked for dropped.

use slean_db::native::{self, Held, MAX_STORES, RECHECK, STORE_FILE};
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

/// Writes `bytes` at `path` as a rebuild does: under another name, then renamed into place (a new
/// file at the path).
fn replace(path: &std::path::Path, bytes: &[u8]) {
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, bytes).unwrap();
    std::fs::rename(&tmp, path).unwrap();
}

/// spec 017 FR49 (perf-daemon: the warm daemon serving a rebuild read a store's and a module's own
/// `.slean`'s old content id and part hashes): a store replaced under the process gives its new
/// modules and part hashes once its file is looked at again; a module's own `.slean` rewritten
/// gives its new module at once; and the process keeps at most `MAX_STORES` stores.
#[test]
fn stores_follow_their_files_and_stay_bounded() {
    let tmp = std::env::temp_dir().join(format!("slean-db-stores-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let search = SearchPath::new(vec![lib_lean()]);
    let closure = open_closure(&search, &[mod_name("Init.Coe")]).unwrap();
    let prelude = values::to_file(values::encode(&closure[..1]).unwrap()).unwrap();
    let coe = values::to_file(values::encode(&closure[1..]).unwrap()).unwrap();
    let no_search = Vec::new;

    // A store replaced under the process.
    let store = tmp.join(STORE_FILE);
    std::fs::write(&store, &prelude).unwrap();
    let first = native::store_at(&store, &no_search).expect("a store");
    assert!(first.reader.has("Init.Prelude"));
    let held = Held::Store(store.clone());
    assert!(native::part_hashes(&held, "Init.Prelude").is_some());
    replace(&store, &coe);
    std::thread::sleep(RECHECK + std::time::Duration::from_millis(100));
    let second = native::store_at(&store, &no_search).expect("a store");
    assert!(second.reader.has("Init.Coe") && !second.reader.has("Init.Prelude"));
    assert_ne!(first.reader.content_id(), second.reader.content_id());
    assert!(native::part_hashes(&held, "Init.Coe").is_some());
    assert!(native::part_hashes(&held, "Init.Prelude").is_none());
    // Asked again within a recheck: the same store, its file not looked at.
    let third = native::store_at(&store, &no_search).expect("a store");
    assert!(std::sync::Arc::ptr_eq(&second, &third));

    // A module's own `.slean` rewritten: its part hashes and id at once.
    let own = tmp.join("M.slean");
    std::fs::write(&own, &prelude).unwrap();
    let held = Held::Own(own.clone());
    assert!(native::part_hashes(&held, "Init.Prelude").is_some());
    replace(&own, &coe);
    assert!(native::part_hashes(&held, "Init.Prelude").is_none());
    assert!(native::part_hashes(&held, "Init.Coe").is_some());
    assert!(native::module_id(&held, "Init.Coe", &no_search).is_some());

    // More stores than a process keeps: the least recently asked for are dropped.
    for i in 0..MAX_STORES + 5 {
        let d = tmp.join(format!("d{i}"));
        std::fs::create_dir_all(&d).unwrap();
        std::fs::hard_link(&store, d.join(STORE_FILE)).unwrap();
        assert!(native::store_at(&d.join(STORE_FILE), &no_search).is_some());
        assert!(native::stores_kept() <= MAX_STORES);
    }
    assert_eq!(native::stores_kept(), MAX_STORES);
    std::fs::remove_dir_all(&tmp).unwrap();
}
