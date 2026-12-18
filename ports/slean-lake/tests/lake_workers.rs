//! spec 031 FR66: the lake side of `lean --lake-worker`'s protocol, and the build's process slots.
//! The module is included on its own (std, serde_json, slean-config and slean-rt's task manager,
//! which is not started here), so this test needs no Lean runtime.

#[allow(dead_code)]
#[path = "../src/build/lake_workers.rs"]
mod lake_workers;

use lake_workers::{
    Answer, Kind, answer, count, covering_index, request, slots_asked, threads, with_slot,
};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::channel;
use std::sync::{Arc, Mutex};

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
            inits: vec![]
        })
    );
    // The modules whose initializers ran in the worker (spec 011 FR32).
    assert_eq!(
        answer(
            r#"{"id": 7, "exit": 0, "stdout": 0, "stderr": 0, "inits": ["Mathlib.Data.Finset.Attr"]}"#,
            7
        ),
        Some(Answer::Ran {
            exit: 0,
            stdout: 0,
            stderr: 0,
            retire: false,
            inits: vec!["Mathlib.Data.Finset.Attr".to_string()]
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
            inits: vec![]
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

/// spec 031 FR66, spec 011 FR32: a module goes to an idle worker whose initialized modules its
/// imports cover, the one holding the most; none covers a module that lacks one of each's; a module
/// whose imports are unknown goes only to a worker where no initializer ran.
#[test]
fn a_module_goes_to_an_idle_worker_its_imports_cover() {
    use std::collections::BTreeSet;
    let set = |m: &[&str]| m.iter().map(|x| x.to_string()).collect::<BTreeSet<_>>();
    let workers = [
        set(&["Mathlib.Data.Finset.Attr"]),
        set(&[]),
        set(&["Mathlib.Data.Finset.Attr", "Mathlib.Tactic.Bound.Attribute"]),
        set(&["Batteries.CodeAction.Attr"]),
    ];
    let module = set(&[
        "Mathlib.Data.Finset.Attr",
        "Mathlib.Tactic.Bound.Attribute",
        "Mathlib.Order.Basic",
    ]);
    assert_eq!(covering_index(workers.iter(), Some(&module)), Some(2));
    let small = set(&["Mathlib.Order.Basic"]);
    assert_eq!(covering_index(workers.iter(), Some(&small)), Some(1));
    assert_eq!(covering_index(workers.iter(), None), Some(1));
    assert_eq!(covering_index(workers[2..].iter(), Some(&small)), None);
}

/// spec 031 FR66: a module's `lean` waits for no other kind of process: with every slot of the
/// others (the C compiler…) taken, a module's `lean` takes a slot of its own at once. Red first:
/// LeanCert's 1-second modules waited 324 s behind a C compilation holding a shared slot.
#[test]
fn a_modules_lean_waits_for_no_other_process() {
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
