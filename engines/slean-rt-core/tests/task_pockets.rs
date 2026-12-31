//! spec 010 FR96: what a task has let begin for others runs though that task never ends by itself, whatever the other workers are at. Its own process: the task manager is
//! global, made here with eight workers.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::session::Session;
use slean_rt_core::task::{lean_init_task_manager_using, lean_task_spawn_core};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::time::{Duration, Instant};

const WORKERS: usize = 8;
/// How many tasks each of the chains has whose tasks wait for the next one.
const LINKS: usize = 3000;

/// How many of the tasks that others wait for have run, for each chain.
static RAN: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];
/// The chains of small tasks go on.
static GO_ON: AtomicBool = AtomicBool::new(true);
/// The chains that haven't ended.
static LEFT: AtomicUsize = AtomicUsize::new(0);

/// A task over `f` of the number `n`, which nobody keeps.
fn queue(f: extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object, n: usize) {
    // SAFETY: a fresh closure of arity 2 with its first argument, a scalar, moved into the task; the task keeps itself alive.
    unsafe {
        let c = lean_alloc_closure(f as *mut c_void, 2, 1);
        lean_closure_set(c, 0, lean_box(n));
        lean_dec(lean_task_spawn_core(c, 0, true));
    }
}

/// Says that it has begun, queues the next one of its chain, and doesn't end before that one has begun: so nobody but another worker can take that.
extern "C" fn waits(n: *mut lean_object, _unit: *mut lean_object) -> *mut lean_object {
    let n = lean_unbox(n);
    let (chain, link) = (n % 2, n / 2);
    RAN[chain].store(link + 1, SeqCst);
    if link + 1 < LINKS {
        queue(waits, n + 2);
        let from = Instant::now();
        while RAN[chain].load(SeqCst) < link + 2 {
            if from.elapsed() > Duration::from_secs(30) {
                eprintln!("the task {} of chain {chain} never begins", link + 1);
                std::process::abort();
            }
            core::hint::spin_loop();
        }
    } else {
        LEFT.fetch_sub(1, SeqCst);
    }
    lean_box(0)
}

/// Queues the next one of its chain, and ends: it goes on with that itself, a thousand times in a moment.
extern "C" fn small(n: *mut lean_object, _unit: *mut lean_object) -> *mut lean_object {
    match GO_ON.load(SeqCst) {
        true => queue(small, lean_unbox(n)),
        false => _ = LEFT.fetch_sub(1, SeqCst),
    }
    lean_box(0)
}

fn all_end(what: &str) {
    let from = Instant::now();
    while LEFT.load(SeqCst) > 0 {
        assert!(
            from.elapsed() < Duration::from_secs(60),
            "{what}: some never end"
        );
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// One test at a time: they share the task manager and the counts.
fn alone() -> std::sync::MutexGuard<'static, ()> {
    static ONE: std::sync::Mutex<()> = std::sync::Mutex::new(());
    static MADE: std::sync::Once = std::sync::Once::new();
    let one = ONE.lock().unwrap_or_else(|e| e.into_inner());
    MADE.call_once(|| {
        // SAFETY: once, before any Lean code runs in this process.
        unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
        slean_rt_core::session::enable();
        slean_rt_core::session::freeze();
        lean_init_task_manager_using(WORKERS as u32);
    });
    one
}

/// spec 010 FR96: two chains whose tasks each wait, without a word to the runtime, until the next one has begun, beside none to six chains of small tasks, whose workers
/// never have to ask anybody: each time another worker is there for it. (It lies with the worker whose task has queued it, which would go on with it at its end.)
#[test]
fn what_a_task_has_queued_runs_though_that_one_never_ends() {
    let _alone = alone();
    for beside in [0, 1, 3, 4] {
        GO_ON.store(true, SeqCst);
        RAN.iter().for_each(|n| n.store(0, SeqCst));
        LEFT.store(2 + beside, SeqCst);
        (0..beside).for_each(|n| queue(small, n));
        (0..2).for_each(|chain| queue(waits, chain));
        let from = Instant::now();
        while RAN.iter().any(|n| n.load(SeqCst) < LINKS) {
            assert!(from.elapsed() < Duration::from_secs(120), "they never end");
            std::thread::sleep(Duration::from_millis(1));
        }
        GO_ON.store(false, SeqCst);
        all_end("beside the small ones");
    }
}

/// How many tasks of a session's have run in it, and how many somewhere else.
static WHERE: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];
static OWN: std::sync::OnceLock<std::sync::Arc<Session>> = std::sync::OnceLock::new();

extern "C" fn of_the_session(_n: *mut lean_object, _unit: *mut lean_object) -> *mut lean_object {
    let own = OWN.get().map(|s| s.id());
    let is = slean_rt_core::session::current().map(|s| s.id());
    WHERE[usize::from(is != own)].fetch_add(1, SeqCst);
    lean_box(0)
}

/// Queues one of the session's, and then the next one of its own chain, which is of none.
extern "C" fn queues_for_another(n: *mut lean_object, _unit: *mut lean_object) -> *mut lean_object {
    let n = lean_unbox(n);
    let own = OWN.get().expect("it's made");
    own.run(|| queue(of_the_session, 0)).expect("a task");
    match n {
        0 => _ = LEFT.fetch_sub(1, SeqCst),
        n => queue(queues_for_another, n - 1),
    }
    lean_box(0)
}

/// spec 010 FR96: a worker goes on with what its task has queued only where that's of the same session: a task of another one, whose place means something in that one's
/// queue alone, is for the others.
#[test]
fn what_a_task_queues_for_another_session_runs_there() {
    let _alone = alone();
    OWN.get_or_init(Session::new);
    LEFT.store(3, SeqCst);
    (0..3).for_each(|_| queue(queues_for_another, LINKS));
    all_end("for a session");
    let from = Instant::now();
    let ran = || WHERE.each_ref().map(|n| n.load(SeqCst));
    while ran()[0] + ran()[1] < 3 * (LINKS + 1) {
        assert!(
            from.elapsed() < Duration::from_secs(60),
            "{:?} of {}",
            ran(),
            3 * (LINKS + 1)
        );
        std::thread::sleep(Duration::from_millis(1));
    }
    assert_eq!(ran(), [3 * (LINKS + 1), 0]);
}
