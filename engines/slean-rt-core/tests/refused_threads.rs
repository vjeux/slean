//! spec 010 FR91: threads that the system refuses. Its own process: it lowers the process's limit.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Object = *mut lean_object;

static GO: AtomicBool = AtomicBool::new(false);
/// How many tasks compute now, and how many did at once.
static NOW: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);

/// Computes until it may end.
extern "C" fn waits(_unit: Object) -> Object {
    MOST.fetch_max(NOW.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
    while !GO.load(Ordering::SeqCst) {
        std::thread::sleep(Duration::from_millis(1));
    }
    NOW.fetch_sub(1, Ordering::SeqCst);
    lean_box(7)
}
extern "C" fn quick(_unit: Object) -> Object {
    lean_box(8)
}

fn spawn_with(prio: u32, f: extern "C" fn(Object) -> Object) -> Object {
    // SAFETY: a fresh closure of arity 1, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), prio, false) }
}
fn spawn(f: extern "C" fn(Object) -> Object) -> Object {
    spawn_with(0, f)
}
fn get(t: Object) -> usize {
    // SAFETY: an owned task whose value is a number.
    lean_unbox(unsafe { lean_task_get_own(t) })
}
fn until(done: impl Fn() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(start.elapsed() < Duration::from_secs(20), "never");
        std::thread::sleep(Duration::from_millis(1));
    }
}
/// The process may have `more` bytes of address space than it has now, or as many as it likes.
fn limit(more: Option<u64>) {
    let status = std::fs::read_to_string("/proc/self/statm").unwrap();
    let pages: u64 = status.split(' ').next().unwrap().parse().unwrap();
    // SAFETY: sets this process's soft limit.
    unsafe {
        let mut l: libc::rlimit = std::mem::zeroed();
        assert_eq!(libc::getrlimit(libc::RLIMIT_AS, &mut l), 0);
        l.rlim_cur = more.map_or(l.rlim_max, |m| pages * 4096 + m);
        assert_eq!(libc::setrlimit(libc::RLIMIT_AS, &l), 0);
    }
}

/// spec 010 FR91: two of four workers compute when the system refuses every further thread. What is queued then waits for
/// those two, a task that should have a thread of its own as well, nothing ends for it, and once there are threads again,
/// four tasks compute at once. (Red first: the thread that queued a task ended with "failed to create thread", and one
/// worker fewer ran for each.)
#[test]
fn a_thread_that_the_system_refuses_costs_nothing() {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(4);
    let two = [spawn(waits), spawn(waits)];
    until(|| NOW.load(Ordering::SeqCst) == 2);
    limit(Some(4 << 20));
    let refused = std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(|| {})
        .is_err();
    assert!(refused, "the limit is too high");
    let start = Instant::now();
    let queued: Vec<Object> = (0..20)
        .map(|i| spawn_with(if i % 5 == 0 { 9 } else { 0 }, quick))
        .collect();
    assert!(
        start.elapsed() < Duration::from_millis(500),
        "{:?}",
        start.elapsed()
    );
    std::thread::sleep(Duration::from_millis(100));
    GO.store(true, Ordering::SeqCst);
    assert_eq!(two.map(get), [7, 7]);
    assert!(queued.into_iter().all(|t| get(t) == 8));
    limit(None);
    GO.store(false, Ordering::SeqCst);
    MOST.store(0, Ordering::SeqCst);
    // (one after the other: a task queued while a worker wakes up is that one's, and starts no other)
    let mut four = Vec::new();
    for n in 1..=4 {
        four.push(spawn(waits));
        until(|| NOW.load(Ordering::SeqCst) == n);
    }
    four.extend([spawn(waits), spawn(waits)]);
    std::thread::sleep(Duration::from_millis(100));
    GO.store(true, Ordering::SeqCst);
    assert!(four.into_iter().all(|t| get(t) == 7));
    assert_eq!(MOST.load(Ordering::SeqCst), 4);
}

/// spec 044 FR47: what a session leaves while the system gives no thread is freed once it gives one again. (Red first: the one thread that freed it all was asked for once, with the first
/// session that ended, and where that was refused nothing that a session left was freed any more.)
#[test]
fn what_a_session_left_is_freed_once_there_is_a_thread() {
    use slean_rt_core::session::{Session, SessionLocal};
    let test = "what_a_session_left_is_freed_once_there_is_a_thread";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr);
        assert!(child.status.success(), "{said}");
        return;
    }
    static FREED: AtomicUsize = AtomicUsize::new(0);
    #[derive(Default)]
    struct Kept;
    impl Drop for Kept {
        fn drop(&mut self) {
            FREED.fetch_add(1, Ordering::SeqCst);
        }
    }
    static KEPT: SessionLocal<Kept> = SessionLocal::new();
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(4);
    let ends = || drop(Session::new().run(|| drop(KEPT.get())));
    limit(Some(2 << 20));
    (0..3).for_each(|_| ends());
    std::thread::sleep(Duration::from_millis(100));
    assert_eq!(FREED.load(Ordering::SeqCst), 0, "the limit is too high");
    limit(None);
    ends();
    until(|| FREED.load(Ordering::SeqCst) == 4);
}

/// spec 044 FR10, spec 010 FR116: a run for which the system has no thread is told so, and so is each one after it; one that comes while a thread works waits for
/// that one, and once there are threads again they all run.
#[test]
fn a_run_without_a_thread_is_told_so() {
    use slean_rt_core::session::Session;
    use slean_rt_core::stop::run_apart;
    let test = "a_run_without_a_thread_is_told_so";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr);
        assert!(child.status.success(), "{said}");
        return;
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let start = Instant::now();
    limit(Some(2 << 20));
    for _ in 0..3 {
        let refused = run_apart(&Session::new(), || 1);
        let why = refused.expect_err("no thread is to be had").to_string();
        assert_eq!(why, "failed to create thread");
    }
    limit(None);
    // (What these left is freed now, and the threads that did it end: there's none for the second below but the first one's.)
    let desks = || {
        let its = std::fs::read_dir("/proc/self/task").unwrap();
        let name = |t: std::io::Result<std::fs::DirEntry>| {
            std::fs::read_to_string(t.unwrap().path().join("comm")).unwrap_or_default()
        };
        its.map(name).filter(|n| n.trim() == "slean-desk").count()
    };
    slean_base::desks::rests(|| {
        until(|| desks() > 0);
        until(|| {
            slean_base::desks::all_that_sleep_end();
            desks() == 0
        });
    });
    // One runs while the system refuses more: the next one waits for its thread.
    static STAYS: AtomicBool = AtomicBool::new(true);
    static RUNS: AtomicBool = AtomicBool::new(false);
    let first = std::thread::spawn(|| {
        let run = || {
            RUNS.store(true, Ordering::SeqCst);
            while STAYS.load(Ordering::SeqCst) {
                std::thread::sleep(Duration::from_millis(1));
            }
            2
        };
        run_apart(&Session::new(), run).unwrap().unwrap()
    });
    let second = std::thread::spawn(|| {
        until(|| RUNS.load(Ordering::SeqCst));
        limit(Some(2 << 20));
        run_apart(&Session::new(), || 3).unwrap().unwrap()
    });
    until(|| RUNS.load(Ordering::SeqCst));
    std::thread::sleep(Duration::from_millis(200));
    assert!(!second.is_finished());
    STAYS.store(false, Ordering::SeqCst);
    assert_eq!((first.join().unwrap(), second.join().unwrap()), (2, 3));
    limit(None);
    for i in 0..20 {
        assert_eq!(run_apart(&Session::new(), move || i).unwrap().unwrap(), i);
    }
    assert!(start.elapsed() < Duration::from_secs(20));
}

/// spec 010 FR91, FR116: whoever waits for all of a session does what it handed in and no thread comes for, also what's handed in while it waits. With threads again it does nothing.
#[test]
fn who_waits_for_a_session_does_what_nobody_comes_for() {
    use slean_base::desks::{Kind, later};
    use slean_rt_core::session::Session;
    let test = "who_waits_for_a_session_does_what_nobody_comes_for";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr);
        assert!(child.status.success(), "{said}");
        return;
    }
    static BY: std::sync::Mutex<Vec<std::thread::ThreadId>> = std::sync::Mutex::new(Vec::new());
    fn hands_one_in() {
        let does = || BY.lock().unwrap().push(std::thread::current().id());
        drop(later(Kind::default(), does));
    }
    /// A task that hands one in once it may.
    extern "C" fn late(_unit: Object) -> Object {
        until(|| GO.load(Ordering::SeqCst));
        hands_one_in();
        lean_box(9)
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(2);
    assert_eq!(get(spawn(quick)), 8);
    let (me, limit_of) = (std::thread::current().id(), Duration::from_secs(20));
    limit(Some(2 << 20));
    let session = Session::new();
    session.run(|| (0..3).for_each(|_| hands_one_in())).unwrap();
    assert_eq!(BY.lock().unwrap().len(), 0);
    assert!(session.wait_idle(Some(limit_of)));
    assert_eq!(*BY.lock().unwrap(), [me; 3]);
    let task = session.run(|| spawn(late).expose_provenance()).unwrap();
    // (It runs before the limit is set: a thread that starts maps more than it keeps, and the limit goes by what's mapped then.)
    static IS_THERE: AtomicBool = AtomicBool::new(false);
    let goes = || {
        IS_THERE.store(true, Ordering::SeqCst);
        std::thread::sleep(Duration::from_millis(200));
        GO.store(true, Ordering::SeqCst);
    };
    let goes = {
        limit(None);
        let goes = std::thread::spawn(goes);
        until(|| IS_THERE.load(Ordering::SeqCst));
        limit(Some(2 << 20));
        goes
    };
    assert!(session.wait_idle(Some(limit_of)));
    assert_eq!(*BY.lock().unwrap(), [me; 4]);
    goes.join().unwrap();
    assert_eq!(get(std::ptr::with_exposed_provenance_mut(task)), 9);
    limit(None);
    session.run(hands_one_in).unwrap();
    until(|| BY.lock().unwrap().len() == 5);
    assert_ne!(BY.lock().unwrap()[4], me);
    assert!(session.wait_idle(Some(limit_of)));
}

/// spec 010 FR118: a try that the system gives no thread for is never made, and says so, also where the one before it has the only thread there is and never ends. Whoever waits makes none
/// himself: he'd wait for good. With threads again they're made.
#[test]
fn a_try_without_a_thread_is_never_made() {
    use slean_rt_core::attempt::{Came, Stop, Tries, Why, side_by_side};
    let test = "a_try_without_a_thread_is_never_made";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr);
        assert!(child.status.success(), "{said}");
        return;
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(4);
    /// The first one never ends if this says so, until the test lets it.
    struct FirstNeverEnds(bool);
    impl Tries for FirstNeverEnds {
        type Out = usize;
        fn run(&self, i: usize, _: &dyn Fn(Stop)) -> usize {
            if i == 0 && self.0 {
                until(|| GO.load(Ordering::SeqCst));
            }
            i
        }
    }
    let run = |first_never_ends, limit: Option<Duration>| {
        side_by_side(
            FirstNeverEnds(first_never_ends),
            vec![limit; 3],
            None,
            &|| false,
        )
    };
    let short = Some(Duration::from_millis(50));
    let none = [
        Came::Never(Why::NoThread),
        Came::Never(Why::NoThread),
        Came::Never(Why::NoThread),
    ];
    limit(Some(2 << 20));
    assert_eq!(run(false, short), none);
    assert_eq!(run(true, None), none);
    limit(None);
    assert_eq!(run(false, None), [0, 1, 2].map(|i| Came::Ended(i, None)));
    // (one that sleeps does all of them, and one that never ends has the only one there is)
    limit(Some(2 << 20));
    assert_eq!(run(false, short), [0, 1, 2].map(|i| Came::Ended(i, None)));
    let came = run(true, short);
    let Came::GoesOn(Why::Late, _) = came[0] else {
        panic!("{came:?}");
    };
    let is_one = |came: &Came<usize>, i| *came == Came::Ended(i, None) || *came == none[0];
    assert!(is_one(&came[1], 1) && is_one(&came[2], 2), "{came:?}");
    limit(None);
    assert_eq!(run(false, short), [0, 1, 2].map(|i| Came::Ended(i, None)));
    GO.store(true, Ordering::SeqCst);
}

/// spec 010 FR118: with one of slean's threads there and no more to be had, all tries that come to an end are made, one after the other: also behind one that waits for something, behind one that
/// stops as it's told once its time is over, and behind one that leaves something which takes a while to go. Only behind one that never ends the others are told that there's no thread, once that
/// one is given up. (By alloc-proof: a thread in one of these counted for nobody for a moment, and whatever lay there just then was refused.)
#[test]
fn one_thread_makes_all_tries_that_end() {
    use slean_base::desks::{Kind, later, rests};
    use slean_rt_core::attempt::{Came, Stop, Tries, Why, side_by_side};
    use std::sync::Arc;
    let test = "one_thread_makes_all_tries_that_end";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr);
        assert!(child.status.success(), "{said}");
        return;
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(1);
    #[derive(Clone, Copy, Debug)]
    enum First {
        Ends,
        Rests,
        StopsWhenTold,
        NeverEnds,
    }
    /// It takes a while to go.
    struct Leaves(bool);
    impl Drop for Leaves {
        fn drop(&mut self) {
            if self.0 {
                std::thread::sleep(Duration::from_millis(20));
            }
        }
    }
    struct All(First, bool);
    impl Tries for All {
        type Out = usize;
        fn run(&self, i: usize, stops: &dyn Fn(Stop)) -> usize {
            let is_told = Arc::new(AtomicBool::new(false));
            let (told, leaves) = (is_told.clone(), Leaves(self.1));
            stops(Box::new(move || {
                told.store(true, Ordering::SeqCst);
                drop(leaves);
            }));
            match self.0 {
                _ if i > 0 => {}
                First::Ends => {}
                First::Rests => rests(|| std::thread::sleep(Duration::from_millis(20))),
                First::StopsWhenTold => until(|| is_told.load(Ordering::SeqCst)),
                First::NeverEnds => until(|| GO.load(Ordering::SeqCst)),
            }
            i
        }
    }
    let run = |first, leaves| {
        let limits = vec![Some(Duration::from_millis(100)); 5];
        side_by_side(All(first, leaves), limits, None, &|| false)
    };
    let desks = || {
        let its = std::fs::read_dir("/proc/self/task").unwrap();
        let name = |t: std::io::Result<std::fs::DirEntry>| {
            std::fs::read_to_string(t.unwrap().path().join("comm")).unwrap()
        };
        its.map(name).filter(|n| n.trim() == "slean-desk").count()
    };
    rests(|| later(Kind::default().on_its_own(), || ()).get());
    assert_eq!(desks(), 1);
    // (whoever waits looks all the time, and not only when he's told: so he hands in the next one at any moment of the one before)
    let (me, is_over) = (std::thread::current(), Arc::new(AtomicBool::new(false)));
    let over = is_over.clone();
    let wakes = std::thread::spawn(move || {
        while !over.load(Ordering::SeqCst) {
            me.unpark();
            std::thread::sleep(Duration::from_micros(20));
        }
    });
    std::thread::sleep(Duration::from_millis(20));
    limit(Some(2 << 20));
    let mut wrongs = Vec::new();
    for round in 0..20 {
        for first in [First::Ends, First::Rests, First::StopsWhenTold] {
            for leaves in [false, true] {
                let came = run(first, leaves);
                let is_right =
                    |(i, came): (usize, &Came<usize>)| matches!(came, Came::Ended(n, _) if *n == i);
                if !came.iter().enumerate().all(is_right) {
                    wrongs.push(format!(
                        "{first:?}, leaves something: {leaves}, round {round}: {came:?}"
                    ));
                }
            }
        }
    }
    assert_eq!(desks(), 1);
    println!("{} of 120 wrong", wrongs.len());
    assert!(wrongs.is_empty(), "{}", wrongs[0]);
    let came = run(First::NeverEnds, false);
    assert!(matches!(came[0], Came::GoesOn(Why::Late, _)), "{came:?}");
    assert!(
        came[1..]
            .iter()
            .all(|came| *came == Came::Never(Why::NoThread)),
        "{came:?}"
    );
    is_over.store(true, Ordering::SeqCst);
    wakes.join().unwrap();
    limit(None);
    GO.store(true, Ordering::SeqCst);
}

/// spec 010 FR116: with one of slean's threads there and no more to be had, whatever needs a thread is done by that one, at whatever moment of its going to sleep it's handed in: also while
/// somebody else wakes it for something, and while it gives back what an ended run left.
#[test]
fn the_one_thread_that_is_there_is_never_missed() {
    use slean_base::desks::{Kind, later, rests, this_one};
    use std::sync::Arc;
    let test = "the_one_thread_that_is_there_is_never_missed";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr);
        assert!(child.status.success(), "{said}");
        return;
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(1);
    let one = rests(|| later(Kind::default().on_its_own(), this_one).get());
    let one = Arc::new(one.expect("one of the desks'"));
    let is_over = Arc::new(AtomicBool::new(false));
    let how = Arc::new(AtomicUsize::new(0));
    // 1: hands in what nobody waits for, so that it wakes that thread. 2: tells it to let go of what it keeps.
    let beside = {
        let (one, is_over, how) = (one.clone(), is_over.clone(), how.clone());
        std::thread::spawn(move || {
            while !is_over.load(Ordering::SeqCst) {
                match how.load(Ordering::SeqCst) {
                    1 => drop(later(Kind::default(), || ())),
                    2 => one.lets_go(),
                    _ => {}
                }
                for _ in 0..200 {
                    std::hint::spin_loop();
                }
            }
        })
    };
    std::thread::sleep(Duration::from_millis(20));
    limit(Some(2 << 20));
    let mut missed = [0; 3];
    for beside in 0..3 {
        how.store(beside, Ordering::SeqCst);
        for round in 0..20_000 {
            let its = later(Kind::default().on_its_own(), move || round);
            its.tells_if_refused(std::thread::current());
            its.wakes_me();
            rests(|| {
                while !its.is_over() {
                    std::thread::park();
                }
            });
            missed[beside] += usize::from(its.is_refused());
            for _ in 0..round % 512 {
                std::hint::spin_loop();
            }
        }
    }
    how.store(0, Ordering::SeqCst);
    is_over.store(true, Ordering::SeqCst);
    beside.join().unwrap();
    limit(None);
    println!(
        "missed of 20,000: alone, beside one that wakes it, beside one that tells it: {missed:?}"
    );
    assert_eq!(missed, [0; 3]);
}

/// spec 010 FR116: a worker of the task manager's that the system refuses gets the room of one of slean's threads that sleeps, so a process whose own work left as many as it may have goes
/// on. (Red first: "failed to create thread", as nobody computed.) And a process that it refuses gets it, too.
#[test]
fn who_sleeps_makes_room_for_a_worker() {
    use slean_base::desks::each;
    let test = "who_sleeps_makes_room_for_a_worker";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .env("LEAN_NUM_THREADS", "12")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr);
        assert!(child.status.success(), "{said}");
        return;
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let threads = || std::fs::read_dir("/proc/self/task").unwrap().count();
    let begun = AtomicUsize::new(0);
    each(12, |_| {
        begun.fetch_add(1, Ordering::SeqCst);
        until(|| begun.load(Ordering::SeqCst) == 12);
    });
    std::thread::sleep(Duration::from_millis(200));
    let before = threads();
    assert!(before >= 12, "{before} threads");
    lean_init_task_manager_using(4);
    // (each of the desks' has a stack of 4 GiB, and a worker one of 1 GiB at most: with this limit it has room only once one of those is gone)
    limit(Some(2 << 20));
    assert_eq!(get(spawn(quick)), 8);
    assert!(threads() <= before, "{} threads", threads());
    limit(None);
}

/// spec 010 FR116: a thread that ends for another one lets go of what its thread-locals hold, and that may need the task manager's lock: here the last reference to a task that hasn't begun.
/// Whoever starts a thread for a task has that lock, and waits for that end.
#[test]
fn who_ends_for_a_task_s_thread_may_drop_a_task() {
    use slean_base::desks::each;
    let test = "who_ends_for_a_task_s_thread_may_drop_a_task";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .env("LEAN_NUM_THREADS", "12")
            .spawn()
            .unwrap();
        let start = Instant::now();
        while child.try_wait().unwrap().is_none() {
            if start.elapsed() > Duration::from_secs(20) {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("it stands still");
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(child.wait().unwrap().success());
        return;
    }
    struct Kept(Object);
    impl Drop for Kept {
        fn drop(&mut self) {
            // SAFETY: the task's only reference, this one's.
            unsafe { lean_dec(self.0) }
        }
    }
    thread_local! { static KEPT: std::cell::RefCell<Option<Kept>> = const { std::cell::RefCell::new(None) }; }
    extern "C" fn after(v: Object) -> Object {
        // SAFETY: the owned value.
        unsafe { lean_dec(v) };
        lean_box(5)
    }
    /// A task that waits for the promise, which is given back with it.
    fn waits_for_one(prio: u32, keep_alive: bool) -> (Object, Object) {
        // SAFETY: a new promise, its result, and a fresh closure of arity 1, which the task has.
        unsafe {
            let promise = lean_io_promise_new();
            let its = lean_io_promise_result_opt(promise);
            let f = lean_alloc_closure(after as *mut c_void, 1, 0);
            (promise, lean_task_map_core(f, its, prio, false, keep_alive))
        }
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(12);
    let (me, begun) = (std::thread::current().id(), AtomicUsize::new(0));
    each(12, |_| {
        if std::thread::current().id() != me {
            KEPT.set(Some(Kept(waits_for_one(0, false).1)));
        }
        begun.fetch_add(1, Ordering::SeqCst);
        until(|| begun.load(Ordering::SeqCst) == 12);
    });
    std::thread::sleep(Duration::from_millis(200));
    // (one of a thread of its own: it's started as the promise is resolved, with the lock held)
    let (promise, task) = waits_for_one(9, true);
    limit(Some(2 << 20));
    // SAFETY: the promise is resolved once.
    unsafe { lean_dec(lean_io_promise_resolve(lean_box(1), promise)) };
    assert_eq!(get(task), 5);
    limit(None);
}

/// spec 010 FR91: where nobody computes and no thread is to be had, the process ends, and says why, as stock Lean's does; it
/// doesn't stand still.
#[test]
fn with_no_thread_at_all_the_process_ends() {
    let test = "with_no_thread_at_all_the_process_ends";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr).into_owned();
        assert_eq!(
            std::os::unix::process::ExitStatusExt::signal(&child.status),
            Some(libc::SIGABRT),
            "{said}"
        );
        // (what stock Lean v4.36.0 writes for `lake build` under `ulimit -v 12000000`)
        let line = "libc++abi: terminating due to uncaught exception of type lean::exception: failed to create thread: Resource temporarily unavailable\n";
        assert!(said.contains(line), "{said}");
        assert!(!said.contains("panicked"), "{said}");
        return;
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(4);
    limit(Some(4 << 20));
    get(spawn(quick));
    unreachable!("it computed on no thread");
}
