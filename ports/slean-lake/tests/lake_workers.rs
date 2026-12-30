//! spec 031 FR66: the lake side of `lean --lake-worker`'s protocol, and the build's process slots.
//! The module is included on its own (std, serde_json, slean-config and slean-rt's task manager,
//! which is not started here; and `signals`, whose handler ends a build), so this
//! test needs no Lean runtime.

#[allow(dead_code)]
#[path = "../src/build/lake_workers.rs"]
mod lake_workers;
#[cfg(unix)]
#[allow(dead_code)]
#[path = "../src/build/signals.rs"]
mod signals;

use lake_workers::{
    Answer, Kind, answer, at_most, count, request, slots_asked, threads, with_slot, with_slot_again,
};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::channel;
use std::sync::{Arc, Mutex};

/// The process slots are the process's: the tests taking them run one at a time.
static SLOTS_TAKEN: Mutex<()> = Mutex::new(());

/// spec 044 FR35: a worker starting gets its part, among the workers left to start, of what's available beside what others are still to take, however little that is. The
/// build's own process runs modules up to half the machine's memory (its cgroup's limit when less).
#[test]
fn a_worker_gets_what_the_machine_has_left() {
    use lake_workers::{build_budget_mib, worker_budget_mib};
    assert_eq!(worker_budget_mib(64_000, 40_000, 4), 6_000);
    assert_eq!(worker_budget_mib(2_700, 700, 1), 2_000);
    assert_eq!(worker_budget_mib(700, 900, 2), 0, "one module each");
    assert_eq!(worker_budget_mib(64_000, 0, 0), 64_000);
    assert_eq!(build_budget_mib(), (slean_base::mem::total() >> 20) / 2);
}

/// spec 031 FR149: once a module has its slot, wherever it will run, this process may have more files open than it was started with. (On macOS and Windows modules
/// run in other processes, each with pipes to this one, and a login on macOS gives 256.)
#[cfg(unix)]
#[test]
fn a_build_may_have_many_files_open() {
    use nix::sys::resource::{Resource::RLIMIT_NOFILE, getrlimit, setrlimit};
    let _serial = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    let (_, most) = getrlimit(RLIMIT_NOFILE).unwrap();
    let of_a_login = most.min(256);
    setrlimit(RLIMIT_NOFILE, of_a_login, most).unwrap();
    with_slot(Kind::Other, || ());
    assert_eq!(getrlimit(RLIMIT_NOFILE).unwrap().0, of_a_login);
    let (now, _) = with_slot(Kind::Lean, || getrlimit(RLIMIT_NOFILE).unwrap());
    let allowed = if cfg!(target_os = "macos") {
        10_240
    } else {
        65_536
    };
    assert_eq!(now, most.min(allowed));
}

/// spec 031 FR115: a module's priority is the length of the longest chain of the build's modules
/// importing it, itself included, as their headers' imports are recorded.
#[test]
fn a_modules_priority_is_its_longest_chain_of_importers() {
    use lake_workers::schedule::{note_imports, priority};
    use slean_base::name;
    // Names of their own: the schedule is the process's.
    let [a, b, c, d, e, unknown] = [
        name!("Fr106.A"),
        name!("Fr106.B"),
        name!("Fr106.C"),
        name!("Fr106.D"),
        name!("Fr106.E"),
        name!("Fr106.Unknown"),
    ]
    .map(slean_base::names::Name::from);
    note_imports(&a, [b.clone()]);
    note_imports(&b, [c.clone()]);
    note_imports(&d, [c.clone()]);
    assert_eq!(priority(&c), 3);
    assert_eq!(priority(&b), 2);
    assert_eq!(priority(&a), 1);
    assert_eq!(priority(&d), 1);
    // A module importing A, recorded later, lengthens every chain below it.
    note_imports(&e, [a]);
    assert_eq!(priority(&c), 4);
    assert_eq!(priority(&d), 1);
    assert_eq!(priority(&unknown), 1);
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
    let mut holders = vec![];
    for _ in 0..n {
        let (running, released) = (running.clone(), released.clone());
        holders.push(std::thread::spawn(move || {
            with_slot(Kind::Lean, || {
                running.fetch_add(1, Ordering::SeqCst);
                released.lock().unwrap().recv().unwrap();
            })
        }));
    }
    while running.load(Ordering::SeqCst) < n {
        std::thread::yield_now();
    }
    let mut threads = vec![];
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
    // One slot freed: the waiting modules run in it one after the other. (All freed at once, two of
    // them ran at once, and either could note itself first.)
    release.send(()).unwrap();
    for t in threads {
        t.join().unwrap();
    }
    for _ in 1..n {
        release.send(()).unwrap();
    }
    for h in holders {
        h.join().unwrap();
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
        Some(3),
    );
    let v: serde_json::Value = serde_json::from_str(&r).unwrap();
    assert_eq!(v["id"], 7);
    assert_eq!(v["argv"][2], "A.lean");
    assert_eq!(v["cwd"], "/w");
    assert_eq!(v["env"][0][1], "/l");
    assert_eq!(v["run"], 3);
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

/// spec 031 FR147: with no memory left, the `lean` of a job that holds a worker begins beside a module that's at work, which may wait for a task that needs the worker. (Red
/// first: it waited for the module's end, and in a build of eight such jobs beside two modules that each wait for a task of their own both sides waited 19 s, as long as the
/// task manager takes until it lets one more task run.) One that holds none waits until the module has ended.
#[test]
fn a_job_that_holds_a_worker_waits_for_no_room() {
    let _slots = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    if count() < 3 {
        // (they'd wait for a slot)
        return;
    }
    lake_workers::AVAILABLE.store(0, Ordering::SeqCst);
    let (ends, end) = channel::<()>();
    let (begins, has_begun) = channel::<()>();
    let module = std::thread::spawn(move || {
        with_slot(Kind::Lean, || {
            begins.send(()).unwrap();
            end.recv().unwrap();
        })
    });
    has_begun.recv().unwrap();
    let runs = |holds_worker: bool| {
        let (began, has_begun) = channel::<()>();
        let job = std::thread::spawn(move || {
            let runs = || {
                lake_workers::goes_apart();
                began.send(()).unwrap();
            };
            match holds_worker {
                true => lake_workers::with_the_slot_of_a_worker(runs),
                false => with_slot(Kind::Lean, runs),
            }
        });
        (job, has_begun)
    };
    let a_minute = std::time::Duration::from_secs(60);
    let (one, has_begun) = runs(true);
    let went = has_begun.recv_timeout(a_minute).is_ok();
    let (other, has_begun) = runs(false);
    let soon = has_begun.recv_timeout(std::time::Duration::from_millis(300));
    ends.send(()).unwrap();
    let later = has_begun.recv_timeout(a_minute);
    for thread in [module, one, other] {
        thread.join().unwrap();
    }
    lake_workers::AVAILABLE.store(u64::MAX, Ordering::SeqCst);
    assert!(went, "one that holds a worker waited for the module's end");
    assert_eq!((soon.is_ok(), later.is_ok()), (false, true));
}

/// spec 031 FR147: a module that waited for room, and waits by now to hear what the imports of the first process of its own hold, tells the one behind it, which has room.
/// (Red first: that one slept until some module ended, here the first one, which waits for it.)
#[test]
fn one_that_waits_to_hear_wakes_who_has_room() {
    let _slots = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    if count() < 4 {
        // (they'd wait for a slot)
        return;
    }
    // Four of them begin one after another. `runs` gives how to let one go on, once it has begun, and how to end it.
    type Told = std::sync::mpsc::Sender<()>;
    let runs = |holds_worker: bool, goes_apart: bool| {
        let (goes_on, goes) = channel::<()>();
        let (ends, end): (Told, _) = channel();
        let (at, is_at) = channel::<()>();
        let thread = std::thread::spawn(move || {
            let runs = || {
                at.send(()).unwrap();
                goes.recv().unwrap();
                if goes_apart {
                    lake_workers::goes_apart();
                    at.send(()).unwrap();
                }
                end.recv().unwrap();
            };
            match holds_worker {
                true => lake_workers::with_the_slot_of_a_worker(runs),
                false => with_slot(Kind::Lean, runs),
            }
        });
        (thread, goes_on, ends, is_at)
    };
    let a_minute = std::time::Duration::from_secs(60);
    let a_moment = std::time::Duration::from_millis(200);
    let (first, first_goes, first_ends, is_first) = runs(false, false);
    is_first.recv().unwrap();
    first_goes.send(()).unwrap();
    // The second one wants a process of its own, for which there's no room, and the third waits behind it.
    let (second, second_goes, second_ends, is_second) = runs(false, true);
    is_second.recv().unwrap();
    lake_workers::AVAILABLE.store(0, Ordering::SeqCst);
    second_goes.send(()).unwrap();
    std::thread::sleep(a_moment);
    let (third, third_goes, third_ends, is_third) = runs(false, false);
    std::thread::sleep(a_moment);
    // A job that holds a worker takes one without room: the second has to hear what that one's imports hold, and the third has room.
    let (job, job_goes, job_ends, is_job) = runs(true, true);
    is_job.recv().unwrap();
    job_goes.send(()).unwrap();
    is_job.recv().unwrap();
    std::thread::sleep(a_moment);
    lake_workers::AVAILABLE.store(u64::MAX, Ordering::SeqCst);
    let went = is_third.recv_timeout(a_minute / 6).is_ok();
    let waited = is_second.try_recv().is_err();
    third_goes.send(()).unwrap();
    for ends in [first_ends, second_ends, third_ends, job_ends] {
        ends.send(()).unwrap();
    }
    for thread in [first, second, third, job] {
        thread.join().unwrap();
    }
    assert!(went, "who had room slept until another ended");
    assert!(waited, "the second one heard nothing and went");
}

/// spec 031 FR66: a module's `lean` waits for no other kind of process: with every slot of the
/// others (the C compiler…) taken, a module's `lean` takes a slot of its own at once. Red first:
/// LeanCert's 1-second modules waited 324 s behind a C compilation holding a shared slot.
#[test]
fn a_modules_lean_waits_for_no_other_process() {
    let _slots = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(Kind::of("/opt/slean/bin/lean"), Kind::Lean);
    assert_eq!(Kind::of("lean"), Kind::Lean);
    // (the one that Lake starts, by its name on this system: on Windows it was one of the others, whose number nothing but the processors bounds)
    let its = slean_base::toolchain::Toolchain::at("slean").program("lean");
    assert_eq!(Kind::of(its.to_str().unwrap()), Kind::Lean, "{its:?}");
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
    let got = did_run.recv_timeout(std::time::Duration::from_secs(60));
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

/// spec 044 DEC-8 / spec 031 FR66: `enqueue_lean_job` runs module builds as pieces of work of slean's
/// threads (never blocking the caller or holding a `TaskManager` worker) and dispatches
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
    // As many modules as run at once.
    for _ in 0..n {
        let holding = holding.clone();
        let released = released.clone();
        let done_tx = done_tx.clone();
        lake_workers::enqueue_lean_job(1, move || {
            // (a module has its slot: `with_slot(Kind::Lean)` inside takes no second one)
            with_slot(Kind::Lean, || {
                holding.fetch_add(1, Ordering::SeqCst);
                released.lock().unwrap().recv().unwrap();
            });
            done_tx.send(0).unwrap();
        });
    }
    // (as Lake's own thread does, which only looks: else it would have the place of one of them)
    slean_base::desks::rests(|| {
        while holding.load(Ordering::SeqCst) < n {
            std::thread::yield_now();
        }
    });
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
    // One runner released: the queued jobs run in its slot one after the other.
    let done = |k: usize| {
        for _ in 0..k {
            slean_base::desks::rests(|| done_rx.recv_timeout(std::time::Duration::from_secs(60)))
                .expect("all enqueued lean jobs must complete");
        }
    };
    release.send(()).unwrap();
    done(4);
    for _ in 1..n {
        release.send(()).unwrap();
    }
    done(n - 1);
    assert_eq!(*order.lock().unwrap(), [10, 5, 1], "by priority");
    lake_workers::shutdown();
}

/// spec 031 FR66: one limit for every module a build runs, whatever runs it: with every slot held by
/// `lean`s that jobs run themselves, no runner starts a module; one freed, one does. Red first: the
/// runners had as many slots again, and 2N modules ran at once.
#[test]
fn a_runner_and_a_job_share_the_builds_slots() {
    let _g = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    let n = count().max(1);
    let (release, released) = channel::<()>();
    let released = Arc::new(Mutex::new(released));
    let running = Arc::new(AtomicUsize::new(0));
    let most = Arc::new(AtomicUsize::new(0));
    let module = {
        let (running, most) = (running.clone(), most.clone());
        move || {
            let now = running.fetch_add(1, Ordering::SeqCst) + 1;
            most.fetch_max(now, Ordering::SeqCst);
        }
    };
    let jobs: Vec<_> = (0..n)
        .map(|_| {
            let (module, running, released) = (module.clone(), running.clone(), released.clone());
            std::thread::spawn(move || {
                with_slot(Kind::Lean, || {
                    module();
                    released.lock().unwrap().recv().unwrap();
                    running.fetch_sub(1, Ordering::SeqCst);
                })
            })
        })
        .collect();
    while running.load(Ordering::SeqCst) < n {
        std::thread::yield_now();
    }
    let (ran, did_run) = channel::<()>();
    for _ in 0..n {
        let (module, running, ran) = (module.clone(), running.clone(), ran.clone());
        lake_workers::enqueue_lean_job(1, move || {
            module();
            running.fetch_sub(1, Ordering::SeqCst);
            ran.send(()).unwrap();
        });
    }
    let early = did_run.recv_timeout(std::time::Duration::from_millis(300));
    for _ in 0..n {
        release.send(()).unwrap();
    }
    for j in jobs {
        j.join().unwrap();
    }
    for _ in 0..n {
        did_run
            .recv_timeout(std::time::Duration::from_secs(60))
            .expect("the runners' modules run once the jobs' ended");
    }
    lake_workers::shutdown();
    assert!(early.is_err(), "a runner's module ran beside {n} `lean`s");
    assert_eq!(most.load(Ordering::SeqCst), n);
}

/// The in-process runner's calls ([`a_c_only_run_is_never_a_session_of_this_process`]).
static SESSIONS: AtomicUsize = AtomicUsize::new(0);

fn session(
    _lean: &str,
    _args: &[String],
    _env: &[(String, String)],
    _run: Option<&slean_rt::runs::Run>,
) -> Option<lake_workers::Here> {
    SESSIONS.fetch_add(1, Ordering::SeqCst);
    Some(lake_workers::Here::Ran(lake_workers::Ran {
        exit: 0,
        stdout: vec![],
        stderr: vec![],
    }))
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
    assert!(lake_workers::run(missing, &args, &[]).is_some());
    assert_eq!(SESSIONS.load(Ordering::SeqCst), 1);
    // Out of process: no session; the worker it would go to cannot start here.
    let ran = lake_workers::out_of_process(|| lake_workers::run(missing, &args, &[]));
    assert!(ran.is_none());
    assert_eq!(SESSIONS.load(Ordering::SeqCst), 1);
    assert_eq!(slots_asked(Kind::Lean), asked + 2);
    // And the next run is a session again.
    assert!(lake_workers::run(missing, &args, &[]).is_some());
    assert_eq!(SESSIONS.load(Ordering::SeqCst), 2);
}

/// spec 031 FR125: once a signal ends the build nothing starts: neither a module waiting for a
/// runner, nor one that a running module's end releases. The processes running its modules are
/// killed, and the process ends of the signal, as stock Lake does.
#[cfg(unix)]
#[test]
fn a_signal_ends_the_build_and_nothing_starts_after_it() {
    use std::io::{BufRead as _, BufReader, Write as _};
    use std::os::unix::process::ExitStatusExt as _;
    use std::process::{Command, Stdio};
    use std::time::Duration;
    const LOG: &str = "LAKE_SIGNAL_CHILD_LOG";
    fn note(what: &str) {
        let log = std::env::var_os(LOG).expect("the child's log");
        let mut f = std::fs::OpenOptions::new().append(true).open(log).unwrap();
        // (in one piece: other modules write at the same time)
        f.write_all(format!("{what}\n").as_bytes()).unwrap();
    }
    /// Whether `is` comes to hold of how many modules have started, looked at ten times a second for a minute.
    fn until(mut is: impl FnMut(usize) -> bool) -> bool {
        let log = std::env::var_os(LOG).expect("the child's log");
        (0..600).any(|_| {
            std::thread::sleep(Duration::from_millis(100));
            is(std::fs::read_to_string(&log).unwrap().lines().count())
        })
    }
    fn module() {
        note("module");
        std::thread::sleep(Duration::from_millis(20));
        for _ in 0..2 {
            lake_workers::enqueue_lean_job(1, module);
        }
    }
    if std::env::var_os(LOG).is_some() {
        // (the signal ends it with this process, which nobody waits for either)
        #[allow(clippy::zombie_processes)]
        let process = Command::new("sleep").arg("120").spawn().unwrap();
        let _running = lake_workers::ModuleProcess::of_one(process.id(), None);
        signals::end_at_signals(|| {
            lake_workers::abandon();
            // One that was starting then notes it yet, late where the machine is busy; after that no more does. Each module starts two,
            // so where any starts after the signal there's never a second without one.
            let (mut last, mut quiet) = (0, 0);
            let at_rest = until(|n| {
                quiet = if n == last { quiet + 1 } else { 0 };
                last = n;
                quiet == 10
            });
            note(if at_rest { "ending" } else { "going on" });
        });
        for _ in 0..4 * count() {
            lake_workers::enqueue_lean_job(1, module);
        }
        assert!(until(|n| n >= count()), "modules run");
        println!("RUNNING {}", process.id());
        std::thread::sleep(Duration::from_secs(120));
        panic!("the signal did not end this process");
    }
    let log = std::env::temp_dir().join(format!("slean-lake-signal-{}", std::process::id()));
    std::fs::write(&log, "").unwrap();
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "a_signal_ends_the_build_and_nothing_starts_after_it",
        ])
        .arg("--nocapture")
        .env(LOG, &log)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
    let process = lines
        .find_map(|l| Some(l.unwrap().strip_prefix("RUNNING ")?.to_string()))
        .expect("the child runs its modules");
    let kill = Command::new("kill")
        .args(["-INT", &child.id().to_string()])
        .status();
    assert!(kill.unwrap().success());
    let exit = child.wait().unwrap();
    assert_eq!(exit.signal(), Some(2), "SIGINT ends it: {exit:?}");
    let text = std::fs::read_to_string(&log).unwrap();
    assert!(
        text.ends_with("module\nending\n"),
        "modules started before it, and none after it: {}",
        text.lines().last().unwrap_or("nothing")
    );
    // Killed: gone, or a zombie nothing waits for.
    let state = Command::new("ps")
        .args(["-o", "stat=", "-p", &process])
        .output();
    let state = String::from_utf8(state.unwrap().stdout).unwrap();
    assert!(
        matches!(state.trim().chars().next(), None | Some('Z')),
        "a module's process is left running: {state}"
    );
    let _ = std::fs::remove_file(&log);
}

/// spec 031 FR144: a module that the system refuses a thread beside others runs again once fewer of those do, and one that is refused as the only one is given
/// out as it is. Then the build comes back to as many as before.
#[test]
fn a_module_that_is_refused_runs_again_beside_fewer() {
    let _slots = SLOTS_TAKEN.lock().unwrap_or_else(|e| e.into_inner());
    // (a machine that runs one module at a time has none beside it)
    let beside = 3.min(count() - 1);
    if beside > 0 {
        refused_beside(beside);
    }
    let tries = AtomicUsize::new(0);
    let gives = with_slot_again(Kind::Lean, || {
        tries.fetch_add(1, Ordering::SeqCst);
        Err::<u32, u32>(7)
    });
    let tries = tries.load(Ordering::SeqCst);
    // (once for each time that the number was halved, and once by itself)
    assert!((1..=2).contains(&tries), "{tries} times");
    assert_eq!((gives, at_most()), (7, 1));
    let mut ended = 0;
    while at_most() != u64::MAX {
        with_slot(Kind::Lean, || ());
        ended += 1;
        assert!(ended < 100_000, "{} at most for good", at_most());
    }
}

/// One module is refused beside `beside` others that run, which end one by one: it runs again as soon as half as many run at once as ran then.
fn refused_beside(beside: usize) {
    let running = Arc::new(AtomicUsize::new(0));
    let mut others = vec![];
    for _ in 0..beside {
        let (end, ends) = channel::<()>();
        let running = running.clone();
        let thread = std::thread::spawn(move || {
            with_slot(Kind::Lean, || {
                running.fetch_add(1, Ordering::SeqCst);
                ends.recv().unwrap();
                running.fetch_sub(1, Ordering::SeqCst);
            })
        });
        others.push((end, thread));
    }
    while running.load(Ordering::SeqCst) < beside {
        std::thread::yield_now();
    }
    let tries = Arc::new(AtomicUsize::new(0));
    let refused = {
        let (tries, running) = (tries.clone(), running.clone());
        std::thread::spawn(move || {
            with_slot_again(Kind::Lean, || match tries.fetch_add(1, Ordering::SeqCst) {
                0 => Err(9),
                _ => Ok(running.load(Ordering::SeqCst)),
            })
        })
    };
    let mut end_one = || {
        let (end, thread) = others.pop().unwrap();
        end.send(()).unwrap();
        thread.join().unwrap();
    };
    let half = (beside + 1) / 2;
    // (between its try and the new limit it can lose the processor)
    while at_most() == u64::MAX {
        std::thread::yield_now();
    }
    for left in (half..=beside).rev() {
        std::thread::sleep(std::time::Duration::from_millis(100));
        let is = (tries.load(Ordering::SeqCst), at_most());
        assert_eq!(is, (1, half as u64), "beside {left} others");
        end_one();
    }
    assert_eq!(refused.join().unwrap(), half - 1);
    (1..half).for_each(|_| end_one());
}
