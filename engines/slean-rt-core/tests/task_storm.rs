//! spec 044 FR39, spec 010 FR86: tasks that many threads make, end and let go of while sessions end. Its own process: the task
//! manager is global.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_base::random::Random;
use slean_rt_core::lean::*;
use slean_rt_core::session::Session;
use slean_rt_core::stop::run_apart;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

type Object = *mut lean_object;

/// What a promise gives whose last owner went without resolving it.
const DROPPED: usize = 1 << 20;

/// `x + 1`.
extern "C" fn more(x: Object) -> Object {
    lean_box(lean_unbox(x) + 1)
}

/// What a promise's task has: `some n`, or `none`.
extern "C" fn open(o: Object) -> Object {
    if lean_is_scalar(o) {
        return lean_box(DROPPED);
    }
    // SAFETY: an owned `some` of a boxed number.
    unsafe {
        let n = lean_ctor_get(o, 0);
        lean_dec(o);
        n
    }
}

/// `spawn_more x`: a task that has `x + 1` one day.
extern "C" fn spawn_more(x: Object) -> Object {
    // SAFETY: a fresh closure of arity 2 that holds a number.
    unsafe {
        let c = lean_alloc_closure(more_of as *mut c_void, 2, 1);
        lean_closure_set(c, 0, x);
        lean_task_spawn_core(c, 0, false)
    }
}
extern "C" fn more_of(x: Object, _unit: Object) -> Object {
    if lean_unbox(x).is_multiple_of(3) {
        std::thread::yield_now();
    }
    more(x)
}

/// `get t`: waits for the task `t`, as a task.
extern "C" fn get(t: Object, _unit: Object) -> Object {
    // SAFETY: the owned task.
    unsafe { lean_task_get_own(t) }
}

fn closure(f: extern "C" fn(Object) -> Object) -> Object {
    // SAFETY: a fresh closure without arguments.
    unsafe { lean_alloc_closure(f as *mut c_void, 1, 0) }
}

struct Shared(Object);
// SAFETY: a promise or a task, marked as shared by threads, with a reference of its own.
unsafe impl Send for Shared {}

/// The promises that other threads resolve or let go of.
static PROMISES: Mutex<Vec<Shared>> = Mutex::new(Vec::new());
/// The tasks that sessions left behind ([`leave`]), which other threads let go of.
static BEHIND: Mutex<Vec<Shared>> = Mutex::new(Vec::new());
/// How many rounds are left.
static LEFT: AtomicUsize = AtomicUsize::new(0);

/// One promise ends, by its value 7 or without one, or a task that was left behind goes.
fn end_one(dice: &mut Random) {
    let mut of = |all: &mut Vec<Shared>| {
        let i = dice.below(all.len());
        (i < all.len()).then(|| all.swap_remove(i))
    };
    let left = of(&mut BEHIND.lock().unwrap());
    if let Some(t) = left {
        // SAFETY: the task's reference, given up.
        unsafe { lean_dec(t.0) };
    }
    let Some(p) = of(&mut PROMISES.lock().unwrap()) else {
        return;
    };
    // SAFETY: the promise's reference, given up; its value is a number.
    unsafe {
        if dice.below(4) != 0 {
            lean_dec(lean_io_promise_resolve(lean_box(7), p.0));
        }
        lean_dec(p.0);
    }
}

/// Up to five tasks behind a promise, one waiting for the other, that the session leaves behind: other threads end the promise and
/// let go of the tasks, while the session ends or after it.
fn leave(dice: &mut Random) {
    // SAFETY: each task and closure is moved or released once.
    unsafe {
        let p = lean_io_promise_new();
        lean_mark_mt(p);
        let result = lean_io_promise_result_opt(p);
        let mut last = lean_task_map_core(closure(open), result, 0, false, false);
        for _ in 0..dice.below(5) {
            if dice.below(3) == 0 {
                lean_inc(last);
                BEHIND.lock().unwrap().push(Shared(last));
            }
            last = match dice.below(2) {
                0 => lean_task_map_core(closure(more), last, 0, false, false),
                _ => lean_task_bind_core(last, closure(spawn_more), 0, false, false),
            };
        }
        BEHIND.lock().unwrap().push(Shared(last));
        PROMISES.lock().unwrap().push(Shared(p));
    }
}

/// A chain of tasks behind a promise, each of a kind that the dice say. What one waits for is right.
fn round(dice: &mut Random) {
    // SAFETY: each task and closure is moved or released once.
    unsafe {
        let p = lean_io_promise_new();
        lean_mark_mt(p);
        let mut last =
            lean_task_map_core(closure(open), lean_io_promise_result_opt(p), 0, true, false);
        let (mut steps, mut others) = (0, Vec::new());
        let at = dice.below(8);
        for i in 0..8 {
            if i == at {
                PROMISES.lock().unwrap().push(Shared(p));
            }
            lean_inc(last);
            others.push((last, steps));
            let (sync, prio) = (dice.below(2) == 0, dice.below(3) as u32);
            last = match dice.below(6) {
                0..=2 => lean_task_map_core(closure(more), last, prio, sync, false),
                3 | 4 => lean_task_bind_core(last, closure(spawn_more), prio, sync, false),
                _ => {
                    let c = lean_alloc_closure(get as *mut c_void, 2, 1);
                    lean_closure_set(c, 0, last);
                    let waits = lean_task_spawn_core(c, prio, false);
                    lean_task_map_core(closure(more), waits, 0, sync, false)
                }
            };
            steps += 1;
            if dice.below(4) == 0 {
                end_one(dice);
            }
        }
        others.push((last, steps));
        while !others.is_empty() {
            let i = dice.below(others.len());
            let (t, steps) = others.swap_remove(i);
            match dice.below(5) {
                0 => lean_dec(t),
                1 => {
                    lean_io_cancel_core(t);
                    lean_dec(t);
                }
                2 => {
                    let state = lean_io_get_task_state_core(t);
                    let done = lean_io_get_task_state_core(t);
                    // (a `bind` runs, and waits again for the task that it made)
                    assert!(state <= 2 && (state != 2 || done == 2), "{state}, {done}");
                    lean_dec(t);
                }
                _ => {
                    // (whoever waits ends promises until its own has ended)
                    while lean_io_get_task_state_core(t) != 2 {
                        end_one(dice);
                        std::thread::yield_now();
                    }
                    let n = lean_unbox(lean_task_get_own(t));
                    assert!(n == 7 + steps || n == DROPPED + steps, "{n} after {steps}");
                }
            }
        }
    }
}

/// spec 044 FR39: 16 threads make chains of tasks behind promises that any of them resolves or drops, `sync` ones and
/// queued ones, maps and binds, and wait for them, ask how far they are, cancel them and let go of them, half in sessions
/// that end while some still wait for a promise. Each value is the one that the chain has, and the process ends. (Red first: a
/// dead task was freed while the session that made it could still find it in its table, which debug builds assert.)
#[test]
fn a_storm_of_tasks() {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    slean_rt_core::session::enable();
    slean_rt_core::session::freeze();
    lean_init_task_manager_using(4);
    LEFT.store(4000, Ordering::SeqCst);
    let next = || LEFT.try_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1));
    std::thread::scope(|s| {
        for seed in 1..=16 {
            s.spawn(move || {
                let mut dice = Random::of_case(0, seed);
                while next().is_ok() {
                    if seed % 2 == 0 {
                        round(&mut dice);
                        continue;
                    }
                    // (a module's run: what it leaves behind never runs)
                    let seed = dice.bits();
                    let run = move || {
                        keep_or_init_task_manager(8, true);
                        let mut dice = Random::new(seed);
                        for _ in 0..4 {
                            round(&mut dice);
                            leave(&mut dice);
                        }
                    };
                    run_apart(&Session::new(), run).unwrap().unwrap();
                }
            });
        }
    });
    let mut dice = Random::new(1);
    while [&PROMISES, &BEHIND]
        .iter()
        .any(|all| !all.lock().unwrap().is_empty())
    {
        end_one(&mut dice);
    }
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        lean_finalize_task_manager();
        tx.send(()).unwrap();
    });
    rx.recv_timeout(std::time::Duration::from_secs(60))
        .expect("the process didn't end");
}
