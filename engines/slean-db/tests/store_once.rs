//! spec 017 FR44: a store is opened once per process, whatever the threads asking for it at once.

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

/// spec 017 FR44: threads asking for a directory's store at once share the one store opened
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

/// spec 017 FR49: a store asked for its modules from jobs of a rayon pool of the caller's (Lake's
/// build jobs) does not deadlock that pool: a job decoding the store, its decoder locked, does not
/// take up the pool's next job, which asks the same store for another module, while it waits for
/// the decode (perf-daemon: lake deadlocked so).
#[test]
fn a_store_asked_from_rayon_jobs_does_not_deadlock_their_pool() {
    let tmp = std::env::temp_dir().join(format!("slean-db-jobs-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let closure =
        open_closure(&SearchPath::new(vec![lib_lean()]), &[mod_name("Init.Core")]).unwrap();
    let path = tmp.join("jobs.slean");
    std::fs::write(
        &path,
        values::to_file(values::encode(&closure).unwrap()).unwrap(),
    )
    .unwrap();
    let reader = Arc::new(values::StoreReader::open(&path, |_| None).unwrap());
    let (first, last) = (
        closure[0].name.join("."),
        closure.last().unwrap().name.join("."),
    );
    let (done, finished) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        // One worker: the second job waits in its queue while the first decodes.
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .build()
            .unwrap();
        pool.scope(|s| {
            let (a, b) = (reader.clone(), reader.clone());
            s.spawn(move |_| assert!(a.module_files(&last).unwrap().is_some()));
            s.spawn(move |_| assert!(b.module_files(&first).unwrap().is_some()));
        });
        done.send(()).unwrap();
    });
    assert!(
        finished
            .recv_timeout(std::time::Duration::from_secs(300))
            .is_ok(),
        "the pool's jobs deadlocked on the store"
    );
    std::fs::remove_dir_all(&tmp).unwrap();
}
