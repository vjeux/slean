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
/// started, the module's pre-import is its statements before that import followed by that import's
/// own statements, asked for once, whichever of the two comes last.
#[test]
fn the_pre_import_is_the_statements_before_the_last_import_then_its_own() {
    use lake_workers::schedule::{PreImport, import_finished, note_header, note_started};
    let v = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    // Names of their own: the schedule is the process's.
    note_header("Fr6.U", v(&["Fr6.P", "Fr6.Q"]));
    note_header("Fr6.A", v(&["Fr6.X", "Fr6.U", "Fr6.Y"]));
    assert_eq!(import_finished("Fr6.A", "Fr6.X"), None);
    // One import left, not started: nothing yet (the module may be up to date).
    assert_eq!(import_finished("Fr6.A", "Fr6.Y"), None);
    let a = PreImport {
        module: "Fr6.A".to_string(),
        last: "Fr6.U".to_string(),
        header: v(&["Fr6.X", "Fr6.P", "Fr6.Q"]),
    };
    assert_eq!(note_started("Fr6.U"), vec![a]);
    // Asked for once.
    assert_eq!(note_started("Fr6.U"), vec![]);
    assert_eq!(import_finished("Fr6.A", "Fr6.U"), None);
    // The last import started before the others finished; its own statements alone when it is the
    // first statement.
    note_header("Fr6.B", v(&["Fr6.U", "Fr6.Z"]));
    assert_eq!(
        import_finished("Fr6.B", "Fr6.Z").map(|p| p.header),
        Some(v(&["Fr6.P", "Fr6.Q"]))
    );
    // A single import that started: asked for at once.
    note_header("Fr6.D", v(&["Fr6.V"]));
    note_header("Fr6.V", v(&["Fr6.P"]));
    assert_eq!(
        note_started("Fr6.V")
            .into_iter()
            .map(|p| p.module)
            .collect::<Vec<_>>(),
        v(&["Fr6.D"])
    );
    // A last import whose header is not known: no pre-import.
    note_header("Fr6.C", v(&["Fr6.W", "Fr6.Unknown"]));
    assert_eq!(note_started("Fr6.Unknown"), vec![]);
    assert_eq!(import_finished("Fr6.C", "Fr6.W"), None);
}

/// spec 031 FR115: a freed slot goes to the waiting module with the highest priority, whatever
/// the order they asked in.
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
    );
    let v: serde_json::Value = serde_json::from_str(&r).unwrap();
    assert_eq!(v["id"], 7);
    assert_eq!(v["argv"][2], "A.lean");
    assert_eq!(v["cwd"], "/w");
    assert_eq!(v["env"][0][1], "/l");
    assert_eq!(
        answer(r#"{"id": 7, "exit": 1, "stdout": 3, "stderr": 0}"#, 7),
        Some(Answer::Ran {
            exit: 1,
            stdout: 3,
            stderr: 0,
            retire: false,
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
