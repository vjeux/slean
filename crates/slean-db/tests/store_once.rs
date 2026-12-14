//! spec 038 FR1: a store is opened once per process, whatever the threads asking for it at once.

use slean_db::values;
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use std::path::PathBuf;
use std::sync::{Arc, Barrier};

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("lean on PATH or LEAN_SYSROOT");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib/lean")
}

/// spec 038 FR1: threads asking for a directory's store at once share the one store opened
/// (perf-daemon: lake's native build checks modules on many threads, each of which opened, and
/// decoded, a copy of the store of its own: 172 GB).
#[test]
fn threads_asking_at_once_share_one_store() {
    let tmp = std::env::temp_dir().join(format!("slean-db-once-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let closure = open_closure(
        &SearchPath::new(vec![lib_lean()]),
        &[mod_name("Init.Prelude")],
    )
    .unwrap();
    let path = tmp.join(slean_db::native::STORE_FILE);
    std::fs::write(
        &path,
        values::to_file(values::encode(&closure).unwrap()).unwrap(),
    )
    .unwrap();
    let barrier = Arc::new(Barrier::new(16));
    let stores: Vec<_> = (0..16)
        .map(|_| {
            let (b, p, d) = (barrier.clone(), path.clone(), tmp.clone());
            std::thread::spawn(move || {
                b.wait();
                slean_db::native::store_at(&p, &|| vec![d.clone()]).unwrap()
            })
        })
        .collect::<Vec<_>>()
        .into_iter()
        .map(|t| t.join().unwrap())
        .collect();
    assert!(stores.iter().all(|s| Arc::ptr_eq(s, &stores[0])));
    std::fs::remove_dir_all(&tmp).unwrap();
}
