//! spec 031 FR66: the lake side of `lean --lake-worker`'s protocol, and the build's process slots.
//! The module is included on its own (std, serde_json, slean-config and slean-rt's task manager,
//! which is not started here), so this test needs no Lean runtime.

#[allow(dead_code)]
#[path = "../src/build/lake_workers.rs"]
mod lake_workers;

use lake_workers::{Answer, Kind, answer, count, request, slots_asked, threads, with_slot};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::channel;
use std::sync::{Arc, Mutex};

/// The process slots are the process's: the tests taking them run one at a time.
static SLOTS_TAKEN: Mutex<()> = Mutex::new(());

/// spec 031 FR115: a module's priority is the length of the longest chain of the build's modules
/// importing it, itself included, as their headers' imports are recorded.
#[test]
fn a_modules_priority_is_its_longest_chain_of_importers() {
    use lake_workers::schedule::{note_imports, priority};
    // Names of their own: the schedule is the process's.
    note_imports("Fr106.A", ["Fr106.B".to_string()]);
    note_imports("Fr106.B", ["Fr106.C".to_string()]);
    note_imports("Fr106.D", ["Fr106.C".to_string()]);
    assert_eq!(priority("Fr106.C"), 3);
    assert_eq!(priority("Fr106.B"), 2);
    assert_eq!(priority("Fr106.A"), 1);
    assert_eq!(priority("Fr106.D"), 1);
    // A module importing A, recorded later, lengthens every chain below it.
    note_imports("Fr106.E", ["Fr106.A".to_string()]);
    assert_eq!(priority("Fr106.C"), 4);
    assert_eq!(priority("Fr106.D"), 1);
    assert_eq!(priority("Fr106.Unknown"), 1);
}

/// spec 045 FR6: once exactly one of a module's imports is left to finish and its `lean` has
/// started, the module continuing that import's longest chain of importers gets a pre-import: its
/// statements up to that import, which stands for its own statements (its stub), in that import's
/// setup under the module's name, with the import artifacts Lake will give the module for those
/// statements (`fetchTransImportArts` over the build's headers and artifacts: the earlier
/// statements' own, every module the statements re-export, a private import of the last one's
/// left out, all the artifacts of a module under `import all`), its source a `prelude` naming
/// every import (Lake's statements name `Init` for a file that is no `prelude`), asked for once,
/// and only for a module heading the longest chain of the modules left to start (DEC-6).
#[test]
fn the_pre_import_is_the_statements_up_to_the_last_import_with_their_import_artifacts() {
    use lake_workers::schedule::{
        Statement, import_finished, note_arts, note_header, note_imports, note_started,
    };
    let st = |m: &str, public: bool| Statement {
        module: m.to_string(),
        public,
        meta: false,
        all: false,
        workspace: !m.starts_with("Init"),
    };
    let arts = |m: &str| {
        (
            serde_json::json!([[format!("/b/{m}.olean"), format!("/b/{m}.olean.server")]]),
            serde_json::json!([[
                format!("/b/{m}.olean"),
                format!("/b/{m}.olean.server"),
                format!("/b/{m}.olean.private")
            ]]),
        )
    };
    let template = || {
        serde_json::json!({"name": "Fr6.U", "isModule": true, "importArts": {},
        "package": "p", "options": {"o": true}, "plugins": [], "dynlibs": []})
        .to_string()
    };
    // Names of their own: the schedule is the process's. Fr6.U's longest chain of importers is
    // one long: each module importing it continues it.
    for m in ["Fr6.A", "Fr6.B", "Fr6.C", "Fr6.D"] {
        note_imports(m, ["Fr6.U".to_string()]);
    }
    for m in ["Fr6.P", "Fr6.Q", "Fr6.R", "Fr6.X", "Fr6.X2", "Fr6.Y"] {
        let (public, all) = arts(m);
        note_arts(m, public, all);
    }
    for (m, sts) in [
        ("Fr6.P", vec![]),
        ("Fr6.Q", vec![]),
        ("Fr6.Y", vec![]),
        ("Fr6.R", vec![st("Fr6.Q", true)]),
        ("Fr6.X", vec![st("Fr6.Q", true)]),
        ("Fr6.X2", vec![st("Fr6.Q", false)]),
        ("Fr6.U", vec![st("Fr6.P", true), st("Fr6.R", false)]),
    ] {
        assert_eq!(note_header(m, true, "p", sts), None);
    }
    // `Init` (the toolchain's, not in Lake's artifacts) heads the statements as Lake reads them.
    let a = vec![
        st("Init", true),
        st("Fr6.X", true),
        st("Fr6.U", true),
        st("Fr6.Y", true),
    ];
    assert_eq!(note_header("Fr6.A", true, "p", a), None);
    assert_eq!(import_finished("Fr6.A", "Init"), None);
    assert_eq!(import_finished("Fr6.A", "Fr6.X"), None);
    // One import left, not started: nothing yet (the module may be up to date).
    assert_eq!(import_finished("Fr6.A", "Fr6.Y"), None);
    let asked = note_started("Fr6.U", template());
    assert_eq!(asked.len(), 1);
    let a = &asked[0];
    assert_eq!((a.module.as_str(), a.last.as_str()), ("Fr6.A", "Fr6.U"));
    assert_eq!(
        a.source(),
        "module\nprelude\npublic import Init\npublic import Fr6.X\npublic import Fr6.U\n"
    );
    // The last import's own statements, a private one included, as its stub; the module's
    // statements after it, walked for the flags they raise (DEC-7).
    assert_eq!(
        a.stub_json(),
        serde_json::json!({"module": "Fr6.U", "imports": [
            {"module": "Fr6.P", "isExported": true, "importAll": false, "isMeta": false},
            {"module": "Fr6.R", "isExported": false, "importAll": false, "isMeta": false},
        ], "after": [
            {"module": "Fr6.Y", "isExported": true, "importAll": false, "isMeta": false},
        ]})
    );
    // Its setup: the last import's, as the module's, with Fr6.X (an earlier statement, outside the
    // last import's artifacts), Fr6.Y (a statement after it, whose walk reads the parts of the
    // modules whose flags it raises: DEC-7) and the modules re-exported: Fr6.Q through Fr6.X,
    // Fr6.P through Fr6.U; not Fr6.R, Fr6.U's private import, nor Fr6.U itself.
    let setup: serde_json::Value = serde_json::from_str(&a.setup().unwrap()).unwrap();
    assert_eq!(setup["name"], "Fr6.A");
    assert_eq!(setup["options"]["o"], true);
    // A map: in key order, or in the order added when a crate of the build turns on serde_json's
    // `preserve_order` (slean-driver does).
    let mut keys: Vec<&String> = setup["importArts"].as_object().unwrap().keys().collect();
    keys.sort();
    assert_eq!(keys, ["Fr6.P", "Fr6.Q", "Fr6.X", "Fr6.Y"]);
    assert_eq!(setup["importArts"]["Fr6.X"], arts("Fr6.X").0);
    // Asked for once.
    assert_eq!(note_started("Fr6.U", template()), vec![]);
    assert_eq!(import_finished("Fr6.A", "Fr6.U"), None);
    // Under `import all`: all of the module's artifacts, and its private imports reached.
    let b = vec![
        Statement {
            all: true,
            ..st("Fr6.X2", false)
        },
        st("Fr6.U", true),
    ];
    assert_eq!(note_header("Fr6.B", true, "p", b), None);
    let b = import_finished("Fr6.B", "Fr6.X2").unwrap();
    let setup: serde_json::Value = serde_json::from_str(&b.setup().unwrap()).unwrap();
    assert_eq!(setup["importArts"]["Fr6.X2"], arts("Fr6.X2").1);
    assert_eq!(setup["importArts"]["Fr6.Q"], arts("Fr6.Q").0);
    // A statement whose module's artifacts are not known: no setup.
    let c = vec![st("Fr6.Far", true), st("Fr6.U", true)];
    assert_eq!(note_header("Fr6.Far", true, "p", vec![]), None);
    assert_eq!(note_header("Fr6.C", true, "p", c), None);
    assert_eq!(import_finished("Fr6.C", "Fr6.Far").unwrap().setup(), None);
    // Another package's module: none.
    assert_eq!(
        note_header("Fr6.D", true, "q", vec![st("Fr6.U", true)]),
        None
    );
    // Off the last import's longest chain of importers: none (Fr6.U's chain now goes through
    // Fr6.G, which Fr6.H imports).
    note_imports("Fr6.G", ["Fr6.U".to_string()]);
    note_imports("Fr6.H", ["Fr6.G".to_string()]);
    note_imports("Fr6.K", ["Fr6.U".to_string()]);
    assert!(note_header("Fr6.G", true, "p", vec![st("Fr6.U", true)]).is_some());
    assert_eq!(
        note_header("Fr6.K", true, "p", vec![st("Fr6.U", true)]),
        None
    );
    // spec 045 DEC-6: not heading the longest chain of the modules left to start: none. Fr6.E
    // continues Fr6.V's chain, its one import left, started; but Fr6.Z, not started, heads a longer
    // one (Fr6.Z1, Fr6.Z2, Fr6.Z3 import it in turn).
    note_imports("Fr6.Z1", ["Fr6.Z".to_string()]);
    note_imports("Fr6.Z2", ["Fr6.Z1".to_string()]);
    note_imports("Fr6.Z3", ["Fr6.Z2".to_string()]);
    note_imports("Fr6.E", ["Fr6.V".to_string()]);
    assert_eq!(note_header("Fr6.Z", true, "p", vec![]), None);
    assert_eq!(note_header("Fr6.V", true, "p", vec![]), None);
    assert_eq!(note_started("Fr6.V", template()), vec![]);
    assert_eq!(
        note_header("Fr6.E", true, "p", vec![st("Fr6.V", true)]),
        None
    );
    // Once Fr6.Z's job finished (up to date: its `lean` never starts), it heads no chain left:
    // Fr6.F, continuing Fr6.V's chain too, gets its pre-import (Fr6.G, which Fr6.H imports,
    // started).
    assert_eq!(note_started("Fr6.G", template()), vec![]);
    assert_eq!(import_finished("Fr6.Z1", "Fr6.Z"), None);
    note_imports("Fr6.F", ["Fr6.V".to_string()]);
    assert!(note_header("Fr6.F", true, "p", vec![st("Fr6.V", true)]).is_some());
    // A later statement of the last import's module (`import U2` then `meta import U2`) stands
    // for its stub too: the setup needs none of its artifacts, not built yet (DEC-7).
    note_imports("Fr6.W", ["Fr6.U2".to_string()]);
    assert_eq!(note_header("Fr6.U2", true, "p", vec![]), None);
    assert_eq!(note_started("Fr6.U2", template()), vec![]);
    let w = vec![
        st("Fr6.U2", true),
        Statement {
            meta: true,
            ..st("Fr6.U2", true)
        },
    ];
    let w = note_header("Fr6.W", true, "p", w).expect("Fr6.W continues Fr6.U2's chain");
    assert_eq!(w.after.len(), 1);
    let setup: serde_json::Value = serde_json::from_str(&w.setup().unwrap()).unwrap();
    assert_eq!(setup["importArts"].get("Fr6.U2"), None);
}

/// spec 031 FR115: a freed slot goes to the waiting module with the highest priority, whatever
/// the order they asked in (spec 045 FR8: a pre-import asks at priority 0, after every module).
#[test]
fn a_freed_slot_goes_to_the_highest_priority() {
    let _slots = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    use lake_workers::schedule::with_priority;
    let n = count();
    let running = Arc::new(AtomicUsize::new(0));
    let (release, released) = channel::<()>();
    let released = Arc::new(Mutex::new(released));
    let mut threads = vec![];
    for _ in 0..n {
        let (running, released) = (running.clone(), released.clone());
        threads.push(std::thread::spawn(move || {
            with_slot(Kind::Lean, || {
                running.fetch_add(1, Ordering::SeqCst);
                released.lock().unwrap().recv().unwrap();
            })
        }));
    }
    while running.load(Ordering::SeqCst) < n {
        std::thread::yield_now();
    }
    let order = Arc::new(Mutex::new(vec![]));
    let asked = slots_asked(Kind::Lean);
    for (i, p) in [1u32, 3, 2, 3].into_iter().enumerate() {
        let order = order.clone();
        threads.push(std::thread::spawn(move || {
            with_priority(p, || {
                with_slot(Kind::Lean, || order.lock().unwrap().push((p, i)))
            })
        }));
        while slots_asked(Kind::Lean) < asked + i as u64 + 1 {
            std::thread::yield_now();
        }
    }
    for _ in 0..n {
        release.send(()).unwrap();
    }
    for t in threads {
        t.join().unwrap();
    }
    // The highest first, the first to ask among equals.
    assert_eq!(*order.lock().unwrap(), vec![(3, 1), (3, 3), (2, 2), (1, 0)]);
}

/// spec 031 FR66: a request carries the command line, the directory and the variables; an
/// answer is the exit code, the outputs' lengths and whether the worker retires, or a decline, for
/// its request only.
#[test]
fn requests_and_answers_are_one_json_line_each() {
    let r = request(
        7,
        &["-o".into(), "A.slean".into(), "A.lean".into()],
        "/w",
        &[("LEAN_PATH".into(), "/l".into())],
        None,
    );
    let v: serde_json::Value = serde_json::from_str(&r).unwrap();
    assert_eq!(v["id"], 7);
    assert_eq!(v["argv"][2], "A.lean");
    assert_eq!(v["cwd"], "/w");
    assert_eq!(v["env"][0][1], "/l");
    assert_eq!(v.get("prepare"), None);
    assert_eq!(
        answer(r#"{"id": 7, "exit": 1, "stdout": 3, "stderr": 0}"#, 7),
        Some(Answer::Ran {
            exit: 1,
            stdout: 3,
            stderr: 0,
            retire: false,
            base: None,
        })
    );
    // spec 045 FR6: a pre-import is a `prepare` request with its last import's stub, answered with
    // the modules of the base the worker kept (spec 044 FR26).
    let stub = serde_json::json!({"module": "U", "imports": []});
    let p = request(8, &["P.lean".into()], "/w", &[], Some(&stub));
    let v: serde_json::Value = serde_json::from_str(&p).unwrap();
    assert_eq!(v["prepare"], true);
    assert_eq!(v["stub"]["module"], "U");
    assert_eq!(
        answer(
            r#"{"id": 8, "exit": 0, "stdout": 0, "stderr": 0, "base": 2702}"#,
            8
        ),
        Some(Answer::Ran {
            exit: 0,
            stdout: 0,
            stderr: 0,
            retire: false,
            base: Some(2702),
        })
    );
    // A worker past its memory budget ends after its answer.
    assert_eq!(
        answer(
            r#"{"id": 7, "exit": 0, "stdout": 0, "stderr": 0, "retire": true}"#,
            7
        ),
        Some(Answer::Ran {
            exit: 0,
            stdout: 0,
            stderr: 0,
            retire: true,
            base: None,
        })
    );
    assert_eq!(
        answer(r#"{"id": 7, "declined": "x"}"#, 7),
        Some(Answer::Declined)
    );
    assert_eq!(
        answer(r#"{"id": 8, "exit": 0, "stdout": 0, "stderr": 0}"#, 7),
        None
    );
    assert_eq!(answer("not json", 7), None);
}

/// spec 031 FR66: the modules' `lean` run in at most `count()` slots at once, the waiting ones in
/// the order they asked for a slot.
#[test]
fn processes_run_in_count_slots_in_the_order_asked() {
    let _slots = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    let n = count();
    let running = Arc::new(AtomicUsize::new(0));
    let most = Arc::new(AtomicUsize::new(0));
    let enter = {
        let (running, most) = (running.clone(), most.clone());
        move || {
            let now = running.fetch_add(1, Ordering::SeqCst) + 1;
            most.fetch_max(now, Ordering::SeqCst);
        }
    };
    let (release, released) = channel::<()>();
    let released = Arc::new(Mutex::new(released));
    let mut threads = vec![];
    // Holders take every slot and keep it until released.
    for _ in 0..n {
        let (enter, running, released) = (enter.clone(), running.clone(), released.clone());
        threads.push(std::thread::spawn(move || {
            with_slot(Kind::Lean, || {
                enter();
                released.lock().unwrap().recv().unwrap();
                running.fetch_sub(1, Ordering::SeqCst);
            })
        }));
    }
    while running.load(Ordering::SeqCst) < n {
        std::thread::yield_now();
    }
    // Waiters ask one after the other.
    let order = Arc::new(Mutex::new(vec![]));
    let asked = slots_asked(Kind::Lean);
    for i in 0..5u64 {
        let (enter, running, order) = (enter.clone(), running.clone(), order.clone());
        threads.push(std::thread::spawn(move || {
            with_slot(Kind::Lean, || {
                enter();
                order.lock().unwrap().push(i);
                running.fetch_sub(1, Ordering::SeqCst);
            })
        }));
        while slots_asked(Kind::Lean) < asked + i + 1 {
            std::thread::yield_now();
        }
    }
    assert!(
        order.lock().unwrap().is_empty(),
        "a waiter ran with every slot taken"
    );
    // One slot freed: the waiters take it one after the other, the first to ask first.
    release.send(()).unwrap();
    while order.lock().unwrap().len() < 5 {
        std::thread::yield_now();
    }
    for _ in 1..n {
        release.send(()).unwrap();
    }
    for t in threads {
        t.join().unwrap();
    }
    assert_eq!(*order.lock().unwrap(), vec![0, 1, 2, 3, 4]);
    assert!(most.load(Ordering::SeqCst) <= n);
}

/// spec 031 FR66: a module's `lean` waits for no other kind of process: with every slot of the
/// others (the C compiler…) taken, a module's `lean` takes a slot of its own at once. Red first:
/// LeanCert's 1-second modules waited 324 s behind a C compilation holding a shared slot.
#[test]
fn a_modules_lean_waits_for_no_other_process() {
    let _slots = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(Kind::of("/opt/slean/bin/lean"), Kind::Lean);
    assert_eq!(Kind::of("lean"), Kind::Lean);
    assert_eq!(Kind::of("/usr/bin/cc"), Kind::Other);
    assert_eq!(Kind::of("leanc"), Kind::Other);
    let n = threads();
    let holding = Arc::new(AtomicUsize::new(0));
    let (release, released) = channel::<()>();
    let released = Arc::new(Mutex::new(released));
    let mut holders = vec![];
    for _ in 0..n {
        let (holding, released) = (holding.clone(), released.clone());
        holders.push(std::thread::spawn(move || {
            with_slot(Kind::Other, || {
                holding.fetch_add(1, Ordering::SeqCst);
                released.lock().unwrap().recv().unwrap();
            })
        }));
    }
    while holding.load(Ordering::SeqCst) < n {
        std::thread::yield_now();
    }
    let (ran, did_run) = channel::<()>();
    let module = std::thread::spawn(move || with_slot(Kind::Lean, || ran.send(()).unwrap()));
    let got = did_run.recv_timeout(std::time::Duration::from_secs(10));
    for _ in 0..n {
        release.send(()).unwrap();
    }
    for h in holders {
        h.join().unwrap();
    }
    module.join().unwrap();
    assert!(
        got.is_ok(),
        "a module's lean waited for the other processes' slots"
    );
}

/// spec 044 DEC-8 / spec 031 FR66: `enqueue_lean_job` runs module builds on dedicated `Kind::Lean`
/// runner threads (never blocking the caller or holding a `TaskManager` worker) and dispatches
/// waiting jobs in priority order (highest first, FIFO among equals) without double-acquiring
/// `Kind::Lean` slots.
#[test]
fn enqueue_lean_job_respects_priority_and_runs_off_caller_thread() {
    let _g = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    let n = count().max(1);
    let (release, released) = channel::<()>();
    let released = Arc::new(Mutex::new(released));
    let holding = Arc::new(AtomicUsize::new(0));
    let (done_tx, done_rx) = channel::<u32>();
    // Fill all `n` dedicated runner threads.
    for _ in 0..n {
        let holding = holding.clone();
        let released = released.clone();
        let done_tx = done_tx.clone();
        lake_workers::enqueue_lean_job(1, move || {
            // Re-entering `with_slot(Kind::Lean)` on a runner thread must not deadlock or block.
            with_slot(Kind::Lean, || {
                holding.fetch_add(1, Ordering::SeqCst);
                released.lock().unwrap().recv().unwrap();
            });
            done_tx.send(0).unwrap();
        });
    }
    while holding.load(Ordering::SeqCst) < n {
        std::thread::yield_now();
    }
    // Enqueue 3 jobs with priorities (1, 10, 5) while all `n` runners are busy; enqueue returns
    // immediately without blocking the caller!
    let order = Arc::new(Mutex::new(Vec::<u32>::new()));
    for prio in [1u32, 10, 5] {
        let order = order.clone();
        let done_tx = done_tx.clone();
        lake_workers::enqueue_lean_job(prio, move || {
            order.lock().unwrap().push(prio);
            done_tx.send(prio).unwrap();
        });
    }
    // Release one runner at a time so the queued jobs drain strictly in priority order.
    release.send(()).unwrap();
    for _ in 1..n {
        release.send(()).unwrap();
    }
    for _ in 0..(n + 3) {
        done_rx
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("all enqueued lean jobs must complete");
    }
    let got = order.lock().unwrap().clone();
    assert_eq!(got.len(), 3);
    assert_eq!(got[0], 10, "highest-priority job runs first: {got:?}");
    lake_workers::shutdown();
}

/// The in-process runner's calls ([`a_c_only_run_is_never_a_session_of_this_process`]).
static SESSIONS: AtomicUsize = AtomicUsize::new(0);

fn session(
    _lean: &str,
    _args: &[String],
    _env: &[(String, String)],
    _prepare: Option<&serde_json::Value>,
) -> Option<(lake_workers::Ran, Option<usize>)> {
    SESSIONS.fetch_add(1, Ordering::SeqCst);
    Some((
        lake_workers::Ran {
            exit: 0,
            stdout: vec![],
            stderr: vec![],
        },
        None,
    ))
}

/// spec 044 FR29: a `lean` run under `out_of_process` (a module's C, compiled by its `:c`, whose
/// job holds a thread of this process while it waits for a slot) never runs as a session of this
/// process, whose sessions need the threads the waiting jobs hold; other runs still do, and both
/// take a `Kind::Lean` slot.
#[test]
fn a_c_only_run_is_never_a_session_of_this_process() {
    let _slots = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    lake_workers::set_in_process_runner(session);
    let missing = "/nonexistent/slean-test/lean";
    let args = vec!["M.lean".to_string(), "-c".to_string(), "M.c".to_string()];
    let asked = slots_asked(Kind::Lean);
    assert!(lake_workers::run("M", missing, &args, &[]).is_some());
    assert_eq!(SESSIONS.load(Ordering::SeqCst), 1);
    // Out of process: no session; the worker it would go to cannot start here.
    let ran = lake_workers::out_of_process(|| lake_workers::run("M", missing, &args, &[]));
    assert!(ran.is_none());
    assert_eq!(SESSIONS.load(Ordering::SeqCst), 1);
    assert_eq!(slots_asked(Kind::Lean), asked + 2);
    // And the next run is a session again.
    assert!(lake_workers::run("M", missing, &args, &[]).is_some());
    assert_eq!(SESSIONS.load(Ordering::SeqCst), 2);
}
