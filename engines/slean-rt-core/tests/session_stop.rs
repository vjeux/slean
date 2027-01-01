//! What ends a process ends only its session, in a process that runs sessions (spec 044 FR10,
//! FR42). Each case is a child process, which runs sessions that fail and others beside them.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

#[path = "in_a_child/deep_in_c.rs"]
mod deep_in_c;
mod in_a_child;
#[path = "in_a_child/interrupt.rs"]
mod interrupt;
#[path = "in_a_child/memory.rs"]
mod memory;
#[path = "in_a_child/print.rs"]
mod print;

use in_a_child::{case, child, start};
use print::print;
use slean_rt_core::frame::Owned;
use slean_rt_core::session::{Ended, Session};
use slean_rt_core::stop::{Stop, run_apart};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant};

const ABORTED: Stop = Stop::Signal(slean_os::fault::ABORT);

/// How it's said that a process ended by an `abort`, and of an address that isn't there. (The C library that wine has ends a process with 3 where Windows' own does it by an exception.)
const ABORT: [&str; 2] = match cfg!(windows) {
    true => ["exit code: 0xc0000409", "exit code: 3"],
    false => ["signal: 6"; 2],
};
const SEGFAULT: [&str; 2] = match cfg!(windows) {
    true => ["exit code: 0xc0000005"; 2],
    false => ["signal: 11"; 2],
};

/// Whether the child that said `out` came to its end, and its process ended well.
fn is_well(out: &str) -> bool {
    out.contains("all well") && out.ends_with(": 0")
}

/// Whether the process of the child that said `out` ended as one of `these`.
fn ended(out: &str, these: [&str; 2]) -> bool {
    let its = out.rsplit('\n').next().unwrap();
    these.iter().any(|end| its.starts_with(end))
}

/// A session with its output and error captured in files of their own.
struct Captured {
    session: Arc<Session>,
    out: std::fs::File,
    err: std::fs::File,
}

fn captured() -> Captured {
    let session = Session::new();
    let file = |i: usize| {
        let path = std::env::temp_dir().join(format!(
            "slean-stop-{}-{}-{i}",
            std::process::id(),
            session.id()
        ));
        let f = std::fs::File::options()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(&path)
            .unwrap();
        std::fs::remove_file(&path).unwrap();
        session.capture(i, f.try_clone().unwrap()).unwrap();
        f
    };
    let (out, err) = (file(1), file(2));
    Captured { session, out, err }
}

fn text(f: &mut std::fs::File) -> String {
    use std::io::{Read as _, Seek as _};
    let mut s = String::new();
    f.rewind().unwrap();
    f.read_to_string(&mut s).unwrap();
    s
}

#[inline(never)]
fn deep(n: u64) -> u64 {
    let mut a = [n; 32];
    std::hint::black_box(&mut a);
    if n == u64::MAX {
        return a[3];
    }
    deep(n + 1) + a[(n % 32) as usize]
}

/// What [`fail`] has taken, so that the system refuses more.
static TAKEN: std::sync::Mutex<Option<memory::Taken>> = std::sync::Mutex::new(None);

/// Fails as `how` says, on the calling thread.
fn fail(how: &str) {
    match how {
        "overflow" => {
            std::hint::black_box(deep(0));
        }
        "internal" => slean_rt_core::object::internal_panic(b"boom"),
        "size" => slean_rt_core::object::lean_internal_panic_out_of_memory(),
        "memory" => {
            // SAFETY: a size no system gives.
            unsafe { std::hint::black_box(slean_rt_core::alloc::lean_alloc_object(1 << 60)) };
        }
        "refused" => {
            // (nothing smaller: the process's other threads ask for some memory meanwhile, and refused, that ends the process)
            *TAKEN.lock().unwrap() = Some(memory::refuse(16 << 30));
            // SAFETY: 16 GiB, which the system refuses now.
            unsafe { std::hint::black_box(slean_rt_core::alloc::lean_alloc_object(16 << 30)) };
        }
        "abort" => slean_base::panic::abort(),
        "abort-with" => slean_base::panic::abort_with("a check failed"),
        "panic" => panic!("a Rust panic"),
        // spec 010 FR112: what nothing catches, on the thread of Lean's shell and on another
        "shell" => slean_base::panic::in_shell(slean_rt_core::ending::by_the_shell, || {
            slean_base::panic::uncaught("lean::exception", "unreachable code")
        }),
        "uncaught" => slean_base::panic::uncaught("lean::exception", "unreachable code"),
        how => unreachable!("{how}"),
    }
}

/// Ends the child as a program ends: nothing waits for the threads the stopped sessions left. (Not
/// through libtest, which waits to replace the panic hook that a thread stopped in it still reads.)
fn end() -> ! {
    println!("all well");
    slean_rt_core::task::lean_finalize_task_manager();
    slean_rt_core::ending::process_exit(0)
}

/// spec 044 FR10: a stack overflow, an internal panic, a block no machine has, one of 16 GiB the system
/// refuses, a number that is no size, a Rust panic, a failed check and an error that nothing catches (spec 010 FR112: Lean's shell takes it, on
/// its thread) each end their session alone, as they would end its process: with status 1 and the output it had printed, or killed by SIGABRT
/// and without what was not written yet (but on macOS, whose `abort` writes that), their message on its standard error. The process runs the next session, and a
/// session beside them ends as ever; the exit of the process does not wait for the threads left
/// behind.
#[test]
fn what_ends_a_process_ends_only_its_session() {
    let Some(how) = case() else {
        for how in [
            "overflow",
            "internal",
            "memory",
            "refused",
            "size",
            "abort",
            "abort-with",
            "panic",
            "shell",
            "uncaught",
        ] {
            let start = Instant::now();
            let out = child("what_ends_a_process_ends_only_its_session", how);
            assert!(is_well(&out), "{how}: {out}");
            assert!(start.elapsed() < Duration::from_secs(60), "{how}");
        }
        return;
    };
    start();
    let beside = {
        let s = Session::new();
        std::thread::spawn(move || {
            run_apart(&s, || {
                std::thread::sleep(Duration::from_millis(300));
                7
            })
            .unwrap()
        })
    };
    for round in 0..3 {
        let mut c = captured();
        let h = how.clone();
        let r = run_apart(&c.session, move || {
            print("printed");
            fail(&h);
        })
        .unwrap();
        drop(TAKEN.lock().unwrap().take());
        let (stop, message) = match how.as_str() {
            "overflow" => (ABORTED, "\nStack overflow detected. Aborting.\n"),
            "internal" => (Stop::Exit(1), "INTERNAL PANIC: boom\n"),
            "memory" | "refused" | "size" => (Stop::Exit(1), "INTERNAL PANIC: out of memory\n"),
            "abort" => (ABORTED, ""),
            "abort-with" => (ABORTED, "a check failed\n"),
            "shell" => (Stop::Exit(1), "unreachable code\n"),
            "uncaught" => (
                ABORTED,
                "libc++abi: terminating due to uncaught exception of type lean::exception: unreachable code\n",
            ),
            _ => (ABORTED, "a Rust panic"),
        };
        let kept = stop != ABORTED || slean_os::ABORT_WRITES_STREAMS;
        assert_eq!(r, Err(Ended::Stopped(stop)), "{how} {round}");
        let (out, err) = (text(&mut c.out), text(&mut c.err));
        if how == "panic" {
            assert!(err.contains(message), "{err}");
        } else {
            assert_eq!(err, message, "{how} {round}");
        }
        assert_eq!(out, if kept { "printed" } else { "" }, "{how} {round}");
        // the next session, on a thread of its own as every one
        let mut c = captured();
        let r = run_apart(&c.session, || print("fine")).unwrap();
        c.session.flush_streams();
        assert_eq!((r, text(&mut c.out)), (Ok(()), "fine".to_string()));
    }
    assert_eq!(beside.join().unwrap(), Ok(7));
    end();
}

/// spec 010 FR116: a helper that overflows its stack in the middle of a piece ends the session whose piece it is, with stock Lean's words, and that one alone:
/// whoever waits for the piece in that session doesn't wait for ever, a session that waits for what the ended one had begun is told and makes it itself, and
/// one beside them loses nothing. The next sessions find as many helpers as before.
#[test]
fn a_helper_that_is_lost_ends_its_session_alone() {
    use slean_base::desks::{Kind, both, each, later};
    let test = "a_helper_that_is_lost_ends_its_session_alone";
    let Some(how) = case() else {
        for how in ["inside", "both", "for another"] {
            let start = Instant::now();
            let out = child(test, how);
            assert!(is_well(&out), "{how}: {out}");
            assert!(start.elapsed() < Duration::from_secs(60), "{how}");
        }
        return;
    };
    start();
    slean_base::concurrency::set_budget(5);
    let ends = Arc::new(AtomicBool::new(false));
    let beside = {
        let ends = ends.clone();
        std::thread::spawn(move || {
            run_apart(&Session::new(), move || {
                let mut all = 0;
                while !ends.load(Ordering::Relaxed) {
                    let got = each(500, |i| i * 2);
                    assert!(got.iter().enumerate().all(|(i, x)| *x == i * 2));
                    all += 1;
                }
                all
            })
            .unwrap()
        })
    };
    // (more than there are helpers at once)
    for round in 0..6 {
        let mut c = captured();
        // whether the session's own thread came to the end of it
        static WENT_ON: AtomicBool = AtomicBool::new(false);
        static IS_THERE: AtomicBool = AtomicBool::new(false);
        IS_THERE.store(false, Ordering::Relaxed);
        let r = match how.as_str() {
            "inside" => run_apart(&c.session, || {
                let (me, from) = (std::thread::current().id(), Instant::now());
                each(64, |_| {
                    // (its own thread goes on once a helper is there: one comes, as nobody else has the places. Without one this ends well, which is wrong)
                    match std::thread::current().id() == me {
                        true => {
                            while !IS_THERE.load(Ordering::Acquire)
                                && from.elapsed() < Duration::from_secs(20)
                            {
                                std::thread::yield_now();
                            }
                        }
                        false => {
                            IS_THERE.store(true, Ordering::Release);
                            fail("overflow")
                        }
                    }
                });
                WENT_ON.store(true, Ordering::Relaxed);
            }),
            "both" => run_apart(&c.session, || {
                let begun = AtomicBool::new(false);
                let a = || {
                    while !begun.load(Ordering::Acquire) {
                        std::thread::yield_now();
                    }
                };
                both(a, || {
                    begun.store(true, Ordering::Release);
                    fail("overflow");
                });
                WENT_ON.store(true, Ordering::Relaxed);
            }),
            _ => {
                let (hands, over) = std::sync::mpsc::channel();
                let begun = Arc::new(AtomicBool::new(false));
                let is_begun = begun.clone();
                let one = std::thread::spawn(move || {
                    let s = c.session.clone();
                    let r = run_apart(&s, move || {
                        let what = later(Kind::default(), move || {
                            begun.store(true, Ordering::Release);
                            // (until the other one waits for it)
                            std::thread::sleep(Duration::from_millis(30));
                            fail("overflow");
                            5
                        });
                        hands.send(what).unwrap();
                        std::thread::sleep(Duration::from_secs(1000));
                    });
                    (r, c)
                });
                let other = run_apart(&Session::new(), move || {
                    let what = over.recv().unwrap();
                    while !is_begun.load(Ordering::Acquire) {
                        std::thread::yield_now();
                    }
                    what.try_get().unwrap_or(6)
                });
                assert_eq!(other.unwrap(), Ok(6), "{round}");
                let (r, back) = one.join().unwrap();
                c = back;
                r
            }
        };
        assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)), "{how} {round}");
        let message = "\nStack overflow detected. Aborting.\n";
        assert_eq!(text(&mut c.err), message, "{how} {round}");
        assert!(!WENT_ON.load(Ordering::Relaxed), "{how} {round}");
    }
    // as many as ever: five that wait for each other
    let (begun, from) = (AtomicU64::new(0), Instant::now());
    each(5, |_| {
        begun.fetch_add(1, Ordering::SeqCst);
        while begun.load(Ordering::SeqCst) < 5 {
            assert!(from.elapsed() < Duration::from_secs(40), "{begun:?} of 5");
            std::thread::yield_now();
        }
    });
    ends.store(true, Ordering::Relaxed);
    assert!(beside.join().unwrap().unwrap() > 0);
    end();
}

/// spec 044 FR10: what says that memory may be wrong, or that a lock of the C library's may stay
/// taken, still ends the process: a fatal signal, an abort nobody in slean asked for (the C
/// library's, on a heap it finds corrupted), a stack that ends in that library's code, and a machine
/// out of memory, whichever session it hits.
#[test]
fn what_may_have_broken_the_process_ends_it() {
    let test = "what_may_have_broken_the_process_ends_it";
    let Some(how) = case() else {
        for (how, end, message) in [
            ("signal", SEGFAULT, ""),
            (
                "read-only",
                if cfg!(target_os = "macos") {
                    ["signal: 10"; 2]
                } else {
                    SEGFAULT
                },
                "What is read of a module's file is read-only",
            ),
            ("c-abort", ABORT, ""),
            ("deep-in-c", ABORT, "Stack overflow detected. Aborting."),
            (
                "machine",
                ["exit status: 1", "exit code: 1"],
                "INTERNAL PANIC: out of memory",
            ),
        ] {
            let out = child(test, how);
            assert!(ended(&out, end), "{how}: {out}");
            assert!(
                out.contains(message) && !out.contains("all well"),
                "{how}: {out}"
            );
        }
        return;
    };
    start();
    let r = run_apart(&Session::new(), move || match how.as_str() {
        // SAFETY: none: the fault, the abort and the refusals are what the test is for.
        "signal" => unsafe { std::ptr::null_mut::<u64>().add(64).write_volatile(1) },
        // SAFETY: a fresh mapping; as above.
        "read-only" => unsafe {
            let p = slean_os::pages::new(slean_os::page_size()).unwrap() as *mut u64;
            assert!(slean_os::read_only(p.cast(), slean_os::page_size()));
            assert_eq!(p.read_volatile(), 0);
            p.write_volatile(1)
        },
        "c-abort" => slean_os::abort(),
        "deep-in-c" => {
            std::hint::black_box(deep_in_c::deep_in_c(0));
        }
        "machine" => {
            let _taken = memory::refuse(1 << 16);
            // SAFETY: a block at a time, until the system refuses one.
            loop {
                unsafe {
                    std::hint::black_box(slean_rt_core::alloc::lean_alloc_object(memory::A_BLOCK))
                };
            }
        }
        how => unreachable!("{how}"),
    });
    println!("{r:?}");
    end();
}

/// A closure that runs `f` once (its argument the unit value), for a task.
fn closure(f: fn()) -> *mut slean_rt_core::lean::lean_object {
    unsafe extern "C-unwind" fn run(
        f: *mut slean_rt_core::lean::lean_object,
        _: *mut slean_rt_core::lean::lean_object,
    ) -> *mut slean_rt_core::lean::lean_object {
        // SAFETY: the address of a `fn()`, boxed below.
        let f: fn() = unsafe { std::mem::transmute(slean_rt_core::lean::lean_unbox(f)) };
        f();
        slean_rt_core::lean::lean_box(0)
    }
    // SAFETY: a closure of arity 2 with its first argument, a scalar.
    unsafe {
        use slean_rt_core::lean::*;
        let c = lean_alloc_closure(run as *mut std::ffi::c_void, 2, 1);
        lean_closure_set(c, 0, lean_box(f as usize));
        c
    }
}

/// spec 044 FR10: threads that fail at the same time say it once: two of one session, which ends as the first does, and
/// eight of a process without one. Where the first can't say it, as nobody reads its standard error, the session ends all
/// the same.
#[test]
fn failures_at_the_same_time_are_said_once() {
    let test = "failures_at_the_same_time_are_said_once";
    let Some(how) = case() else {
        let out = child(test, "a session's");
        assert!(is_well(&out), "{out}");
        for _ in 0..40 {
            let out = child(test, "a process's");
            assert_eq!(out.matches("INTERNAL PANIC: boom").count(), 1, "{out}");
            assert!(out.ends_with(": 1"), "{out}");
        }
        return;
    };
    start();
    static TOGETHER: std::sync::Barrier = std::sync::Barrier::new(2);
    fn one() {
        TOGETHER.wait();
        fail("internal")
    }
    if how == "a process's" {
        let all = [(); 8].map(|()| std::thread::spawn(one));
        for t in all {
            t.join().unwrap();
        }
    }
    let both = |session: &Arc<Session>| {
        let r = run_apart(session, || {
            // SAFETY: an owned closure at the default priority, for a task that nobody waits for.
            unsafe { slean_rt_core::task::lean_task_spawn_core(closure(one), 0, false) };
            one()
        });
        r.unwrap()
    };
    for round in 0..200 {
        let mut c = captured();
        assert_eq!(
            both(&c.session),
            Err(Ended::Stopped(Stop::Exit(1))),
            "{round}"
        );
        assert_eq!(text(&mut c.err), "INTERNAL PANIC: boom\n", "{round}");
    }
    // (a thread writes until there's no room for any more, and waits there)
    static WRITTEN: AtomicU64 = AtomicU64::new(0);
    let (_unread, full) = std::io::pipe().unwrap();
    let mut fills = full.try_clone().unwrap();
    std::thread::spawn(move || {
        while std::io::Write::write_all(&mut fills, &[0; 64]).is_ok() {
            WRITTEN.fetch_add(1, Ordering::Relaxed);
        }
    });
    let mut before = u64::MAX;
    while before != WRITTEN.load(Ordering::Relaxed) || before == 0 {
        before = WRITTEN.load(Ordering::Relaxed);
        std::thread::sleep(Duration::from_millis(200));
    }
    let session = Session::new();
    session.capture(2, full).unwrap();
    assert_eq!(both(&session), Err(Ended::Stopped(Stop::Exit(1))));
    end();
}

/// spec 044 FR10: once a task has ended its session, with a message, the session prints nothing more: neither does the thread that runs it,
/// which goes on as soon as it's told (`slean_rt_core::reporting`) and says that its run failed.
#[test]
fn nothing_is_said_after_a_stopped_session_s_last_words() {
    let test = "nothing_is_said_after_a_stopped_session_s_last_words";
    if case().is_none() {
        let out = child(test, "last words");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    // (whoever ends the session, once it's told, may take its time)
    static ENDER: std::sync::OnceLock<interrupt::Me> = std::sync::OnceLock::new();
    assert!(ENDER.set(interrupt::me()).is_ok());
    fn ends() {
        // (the test's thread, which waits for the session's end)
        std::thread::spawn(|| interrupt::holds_up(ENDER.get().unwrap()));
        std::thread::sleep(Duration::from_millis(1));
        slean_rt_core::ending::run_exit(3, b"the last words\n")
    }
    for round in 0..20 {
        let mut c = captured();
        let r = run_apart(&c.session, || {
            let reporting = slean_rt_core::reporting::Reporting::begins();
            // SAFETY: an owned closure at the default priority, for a task that nobody waits for.
            unsafe { slean_rt_core::task::lean_task_spawn_core(closure(ends), 0, false) };
            reporting.the_end_comes();
            let failed = Owned::io_user_error("the run failed");
            // SAFETY: an owned result, which nothing else uses, lent for the call and released.
            unsafe {
                let failed = failed.into_raw();
                slean_rt_core::io::lean_io_result_show_error(failed);
                slean_rt_core::lean::lean_dec(failed);
            }
            print("behind the end");
        });
        let ended = Err(Ended::Stopped(Stop::Exit(3)));
        assert_eq!(r.unwrap(), ended, "{round}");
        c.session.flush_streams();
        let said = (text(&mut c.out), text(&mut c.err));
        assert_eq!(said, (String::new(), "the last words\n".into()), "{round}");
    }
    end();
}

/// spec 044 FR56: who waits for what another thread makes goes on when that thread's turn ends, however it does: it made the thing, it
/// failed, its session was stopped, or the evaluation that it was in was left for good. The next one then makes the thing, and all others
/// have that. A turn that was over long before its session is stopped ends nobody else's.
#[test]
fn whoever_waits_for_a_turn_goes_on_however_it_ends() {
    use slean_rt_core::turns::Turns;
    let test = "whoever_waits_for_a_turn_goes_on_however_it_ends";
    if case().is_none() {
        let out = child(test, "turns");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    static TURNS: Turns<u64> = Turns::new();
    static MADE: std::sync::Mutex<Vec<(u64, u64)>> = std::sync::Mutex::new(Vec::new());
    fn made(key: u64) -> Option<u64> {
        let all = MADE.lock().unwrap();
        all.iter().find(|(k, _)| *k == key).map(|(_, by)| *by)
    }
    /// One more than the key of the last turn that somebody had.
    static HAD: AtomicU64 = AtomicU64::new(0);
    /// What was made for `key`; `by` makes it if nobody has, as `how` says, and gives the others time to wait for it before that.
    fn get(key: u64, by: u64, how: impl Fn()) -> u64 {
        match TURNS.there_or_turn(key, || made(key)) {
            Ok(by) => by,
            Err(_turn) => {
                HAD.fetch_max(key + 1, Ordering::AcqRel);
                std::thread::sleep(Duration::from_millis(5));
                how();
                MADE.lock().unwrap().push((key, by));
                by
            }
        }
    }
    type Way = (u64, fn());
    // the first one makes nothing, unless it only returns: whoever comes behind it does
    let ways: [Way; 4] = [
        (0, || ()),
        (1, || fail("internal")),
        (2, || std::panic::resume_unwind(Box::new("fails"))),
        (3, || assert!(slean_rt_core::second_stack::leave())),
    ];
    for (n, (way, how)) in ways.into_iter().cycle().take(60).enumerate() {
        let key = n as u64;
        let first = Session::new();
        let first = std::thread::spawn(move || {
            let run = move || match way {
                3 => drop(slean_rt_core::second_stack::evaluate(|| get(key, 1, how))),
                _ => drop(std::panic::catch_unwind(|| get(key, 1, how))),
            };
            let ended = run_apart(&first, run).unwrap();
            (first, ended.is_err())
        });
        // (on a busy machine the others would come first)
        until(&HAD, key + 1);
        let others: Vec<_> = (2..8)
            .map(|by| std::thread::spawn(move || get(key, by, || ())))
            .collect();
        let others: Vec<u64> = others.into_iter().map(|t| t.join().unwrap()).collect();
        let (_first, stopped) = first.join().unwrap();
        assert_eq!(stopped, way == 1, "{way}");
        assert!(
            others.iter().all(|by| *by == others[0]),
            "{way}: {others:?}"
        );
        assert_eq!(made(key), Some(others[0]), "{way}");
    }
    // the turn of a session that has had it, and is stopped later
    let s = Session::new();
    let r = run_apart(&s, || {
        get(1000, 1, || ());
        let others = std::thread::spawn(|| {
            let _turn = TURNS.begin(1000).ok().expect("nobody has it");
            assert!(TURNS.begin(1001).is_ok());
            std::thread::sleep(Duration::from_millis(100));
            assert!(
                TURNS.begin(1000).is_err(),
                "it was ended by another's session"
            );
        });
        std::thread::sleep(Duration::from_millis(20));
        *LATER.lock().unwrap() = Some(others);
        fail("internal")
    });
    assert_eq!(r.unwrap(), Err(Ended::Stopped(Stop::Exit(1))));
    LATER.lock().unwrap().take().unwrap().join().unwrap();
    end();
}
/// The thread that has a turn as another's session is stopped.
static LATER: std::sync::Mutex<Option<std::thread::JoinHandle<()>>> = std::sync::Mutex::new(None);

/// Waits until `what` is `n`, or more.
fn until(what: &AtomicU64, n: u64) {
    while what.load(Ordering::Acquire) < n {
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// spec 044 FR56: a thread that goes on after another one of its session was stopped may begin a turn, and fail in it as well (where
/// the memory is all gone, one after the other does): the turn holds nobody up all the same.
#[test]
fn a_turn_that_begins_in_a_stopped_session_holds_nobody_up() {
    use slean_rt_core::turns::Turns;
    let test = "a_turn_that_begins_in_a_stopped_session_holds_nobody_up";
    if case().is_none() {
        let out = child(test, "late turns");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    static TURNS: Turns<u64> = Turns::new();
    static ENDED: AtomicU64 = AtomicU64::new(0);
    static THERE: AtomicU64 = AtomicU64::new(0);
    static BEGUN: AtomicU64 = AtomicU64::new(0);
    for i in 1..=5 {
        let r = run_apart(&Session::new(), || {
            let late = || {
                let i = ENDED.load(Ordering::Acquire) + 1;
                THERE.store(i, Ordering::Release);
                until(&ENDED, i);
                let _turn = TURNS.begin(i);
                BEGUN.store(i, Ordering::Release);
                fail("internal")
            };
            // SAFETY: an owned closure, for a task with a thread of its own, that nobody waits for.
            unsafe {
                let t = slean_rt_core::task::lean_task_spawn_core(closure(late), 9, true);
                slean_rt_core::lean::lean_dec(t);
            }
            until(&THERE, ENDED.load(Ordering::Acquire) + 1);
            fail("internal")
        });
        assert_eq!(r.unwrap(), Err(Ended::Stopped(Stop::Exit(1))));
        ENDED.store(i, Ordering::Release);
        until(&BEGUN, i);
        let begun = Instant::now();
        while let Err(others) = TURNS.begin(i) {
            others.wait(Some(Duration::from_secs(1)));
            assert!(
                begun.elapsed() < Duration::from_secs(20),
                "{i}: it waits for ever"
            );
        }
    }
    end();
}

/// spec 044 FR56, FR39: a task that a session left running, which ended well, may have a turn, begun before that end or after it, and
/// fail in it: nobody ends that session once more, and the turn holds nobody up all the same.
#[test]
fn a_turn_of_a_task_that_a_session_left_holds_nobody_up() {
    use slean_rt_core::turns::Turns;
    let test = "a_turn_of_a_task_that_a_session_left_holds_nobody_up";
    if case().is_none() {
        let out = child(test, "left turns");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    static TURNS: Turns<u64> = Turns::new();
    static ENDED: AtomicU64 = AtomicU64::new(0);
    static THERE: AtomicU64 = AtomicU64::new(0);
    static BEGUN: AtomicU64 = AtomicU64::new(0);
    for i in 1..=6 {
        let r = run_apart(&Session::new(), || {
            let left = || {
                let i = ENDED.load(Ordering::Acquire) + 1;
                // (an odd one has its turn as the session ends, an even one begins it after that)
                let before = (i % 2 == 1).then(|| TURNS.begin(i));
                THERE.store(i, Ordering::Release);
                until(&ENDED, i);
                let _after = before.is_none().then(|| TURNS.begin(i));
                BEGUN.fetch_max(i, Ordering::AcqRel);
                fail(if i % 3 == 0 { "overflow" } else { "internal" })
            };
            // SAFETY: an owned closure, for a task with a thread of its own, that nobody waits for.
            unsafe {
                let t = slean_rt_core::task::lean_task_spawn_core(closure(left), 9, true);
                slean_rt_core::lean::lean_dec(t);
            }
            until(&THERE, ENDED.load(Ordering::Acquire) + 1);
        });
        assert_eq!(r.unwrap(), Ok(()), "{i}");
        ENDED.store(i, Ordering::Release);
        until(&BEGUN, i);
        let begun = Instant::now();
        while let Err(others) = TURNS.begin(i) {
            others.wait(Some(Duration::from_secs(1)));
            assert!(
                begun.elapsed() < Duration::from_secs(20),
                "{i}: it waits for ever"
            );
        }
    }
    end();
}

/// spec 044 FR56, FR48: a run that left the process goes on until it changes something outside, and stays there for good: it's no
/// failure, and a turn that it has then holds nobody up.
#[test]
fn a_turn_of_a_run_that_left_the_process_holds_nobody_up() {
    use slean_rt_core::turns::Turns;
    let test = "a_turn_of_a_run_that_left_the_process_holds_nobody_up";
    if case().is_none() {
        let out = child(test, "left");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    static TURNS: Turns<u64> = Turns::new();
    static BEGUN: AtomicBool = AtomicBool::new(false);
    let s = Session::new();
    s.shares_process(true);
    let r = run_apart(&s, || {
        let _turn = TURNS.begin(1);
        BEGUN.store(true, Ordering::Release);
        assert!(slean_rt_core::session::leave("a whole process"));
        slean_rt_core::runs::effect();
        unreachable!("its process would be gone")
    });
    assert!(matches!(r.unwrap(), Err::<(), _>(Ended::Left)));
    assert!(BEGUN.load(Ordering::Acquire));
    let begun = Instant::now();
    while let Err(others) = TURNS.begin(1) {
        others.wait(Some(Duration::from_secs(1)));
        assert!(
            begun.elapsed() < Duration::from_secs(20),
            "it waits for ever"
        );
    }
    end();
}

/// spec 044 FR10: a session's task that fails ends its session, although the thread that runs the
/// session waits for the task for ever. The task manager starts another worker in the place of the
/// one that stopped: with 2 workers, 20 sessions each lose one, and the next session's tasks still
/// run.
#[test]
fn a_task_that_fails_ends_its_session_and_costs_no_worker() {
    if case().is_none() {
        let out = child(
            "a_task_that_fails_ends_its_session_and_costs_no_worker",
            "tasks",
        );
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    static RAN: AtomicU64 = AtomicU64::new(0);
    let task = |f: fn()| {
        // SAFETY: an owned closure at the default priority; the task's value is read once it is
        // there, and the task released.
        unsafe {
            use slean_rt_core::lean::*;
            let t = slean_rt_core::task::lean_task_spawn_core(closure(f), 0, false);
            slean_rt_core::task::lean_task_get(t);
            lean_dec(t);
        }
    };
    for i in 0..20 {
        let how: fn() = if i % 2 == 0 {
            || fail("overflow")
        } else {
            || fail("internal")
        };
        let r = run_apart(&Session::new(), move || task(how)).unwrap();
        let stop = if i % 2 == 0 { ABORTED } else { Stop::Exit(1) };
        assert_eq!(r, Err(Ended::Stopped(stop)), "{i}");
        let r = run_apart(&Session::new(), move || {
            for _ in 0..4 {
                task(|| {
                    RAN.fetch_add(1, Ordering::Relaxed);
                });
            }
        });
        assert_eq!(r.unwrap(), Ok(()), "{i}");
        assert_eq!(RAN.load(Ordering::Relaxed), 4 * (i + 1));
    }
    end();
}

/// spec 044 FR10, FR39: a run that is over ends as it did, whatever stops afterwards: `lean`'s
/// process would be gone. A task it left running, on a standard worker or a thread of its own, that
/// overflows its stack later says nothing and costs the other sessions no worker; a run that fails
/// on its way out after `IO.Process.exit` ends with the code it exited with.
#[test]
fn what_stops_after_a_run_is_over_ends_nothing() {
    if case().is_none() {
        let out = child("what_stops_after_a_run_is_over_ends_nothing", "late");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    static FAILED: AtomicU64 = AtomicU64::new(0);
    static RAN: AtomicU64 = AtomicU64::new(0);
    for i in 0..20 {
        let mut c = captured();
        let r = run_apart(&c.session, move || {
            print("done");
            // SAFETY: owned closures; the tasks are released at once, kept alive by the manager.
            unsafe {
                use slean_rt_core::lean::*;
                let late = || {
                    std::thread::sleep(Duration::from_millis(20));
                    FAILED.fetch_add(1, Ordering::Relaxed);
                    fail("overflow")
                };
                // a standard worker's, then one with a thread of its own
                for priority in [0, 9] {
                    lean_dec(slean_rt_core::task::lean_task_spawn_core(
                        closure(late),
                        priority,
                        true,
                    ));
                }
            }
        });
        assert_eq!(r.unwrap(), Ok(()), "{i}");
        assert_eq!(
            (text(&mut c.out), text(&mut c.err)),
            ("done".into(), "".into())
        );
        let mut c = captured();
        let r = run_apart(&c.session, || {
            print("before");
            assert!(slean_rt_core::session::end_by_exit(3));
            fail("overflow")
        });
        assert_eq!(r.unwrap(), Err(Ended::Exit(3)), "{i}");
        assert_eq!(
            (text(&mut c.out), text(&mut c.err)),
            ("before".into(), "".into())
        );
        let r = run_apart(&Session::new(), || {
            for _ in 0..4 {
                // SAFETY: an owned closure at the default priority; the task's value is read once it
                // is there, and the task released.
                unsafe {
                    use slean_rt_core::lean::*;
                    let ran = || {
                        RAN.fetch_add(1, Ordering::Relaxed);
                    };
                    let t = slean_rt_core::task::lean_task_spawn_core(closure(ran), 0, false);
                    slean_rt_core::task::lean_task_get(t);
                    lean_dec(t);
                }
            }
        });
        assert_eq!(r.unwrap(), Ok(()), "{i}");
        assert_eq!(RAN.load(Ordering::Relaxed), 4 * (i + 1));
    }
    let until = Instant::now() + Duration::from_secs(20);
    while FAILED.load(Ordering::Relaxed) < 40 && Instant::now() < until {
        std::thread::sleep(Duration::from_millis(5));
    }
    assert_eq!(FAILED.load(Ordering::Relaxed), 40);
    end();
}

/// spec 044 FR10: an exit in a task ends its session at once, whatever the thread that runs it does, which asks nobody whether it should stop: `lean`'s process would be gone. What the session printed before that is its
/// output, and nothing after it; and it's known of the session that something of it runs on, as it is of one that a task goes on in, and not of one that's through.
#[test]
fn an_exit_in_a_task_waits_for_nobody() {
    let test = "an_exit_in_a_task_waits_for_nobody";
    let Some(how) = case() else {
        for how in ["one that spins", "a task that spins"] {
            let out = child(test, how);
            assert!(is_well(&out), "{how}: {out}");
        }
        return;
    };
    start();
    static STOPS: AtomicBool = AtomicBool::new(false);
    static MINE: AtomicU64 = AtomicU64::new(0);
    let spins = || {
        // (whoever waits for it all the same learns that it was too long)
        let begun = Instant::now();
        while !STOPS.load(Ordering::Acquire) && begun.elapsed() < Duration::from_secs(20) {
            std::thread::sleep(Duration::from_millis(1));
        }
        print("late");
        MINE.fetch_add(1, Ordering::Release);
    };
    let task = |f: fn(), prio: u32| {
        // SAFETY: an owned closure; the task is released at once, kept alive by the manager.
        unsafe {
            use slean_rt_core::lean::*;
            let t = slean_rt_core::task::lean_task_spawn_core(closure(f), prio, true);
            lean_dec(t);
        }
    };
    let exits = || {
        std::thread::sleep(Duration::from_millis(20));
        assert!(slean_rt_core::session::end_by_exit(3));
    };
    let is_through = |s: &Arc<Session>| {
        let begun = Instant::now();
        while s.runs_on() && begun.elapsed() < Duration::from_secs(20) {
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(!s.runs_on());
    };
    for (i, prio) in [0, 9].into_iter().cycle().take(20).enumerate() {
        let mut c = captured();
        let its_own = how == "one that spins";
        let (begun, n) = (Instant::now(), MINE.load(Ordering::Acquire));
        let r = run_apart(&c.session, move || {
            print("before");
            match its_own {
                true => {
                    task(exits, prio);
                    spins();
                }
                false => {
                    task(spins, prio);
                    exits();
                }
            }
        });
        assert_eq!(r.unwrap(), Err(Ended::Exit(3)), "{i}");
        let took = begun.elapsed();
        assert!(took < Duration::from_secs(5), "{i}: {took:?}");
        assert_eq!(c.session.exit_code(), Some(3));
        assert_eq!(text(&mut c.out), "before", "{i}");
        assert!(c.session.runs_on(), "{i}");
        // (another one beside it has all that it needs)
        let next = Session::new();
        assert_eq!(run_apart(&next, || 7).unwrap(), Ok(7));
        is_through(&next);
        if i == 19 {
            // (the process's end doesn't wait for it either)
            break;
        }
        STOPS.store(true, Ordering::Release);
        is_through(&c.session);
        STOPS.store(false, Ordering::Release);
        assert_eq!(MINE.load(Ordering::Acquire), n + 1);
        assert_eq!(text(&mut c.out), "before", "{i}");
    }
    end();
}

/// Allocates and frees Lean objects and Rust blocks of many sizes until `stop`, some freed by
/// another thread, checking that each holds what was written to it when it is freed.
fn churn(seed: u64, stop: &AtomicBool) -> u64 {
    let mut random = slean_base::random::Random::new(seed);
    let mut next = move || random.bits();
    let mut live: Vec<(Box<[u64]>, u64)> = Vec::new();
    let mut n = 0u64;
    while !stop.load(Ordering::Relaxed) {
        let r = next();
        let words = 1 + (r % if r.is_multiple_of(97) { 6000 } else { 60 }) as usize;
        live.push((vec![r; words].into_boxed_slice(), r));
        if live.len() > 400 {
            let i = (next() % live.len() as u64) as usize;
            let (b, tag) = live.swap_remove(i);
            assert!(
                b.iter().all(|w| *w == tag),
                "a block another thread wrote to"
            );
            if tag.is_multiple_of(64) {
                // freed by another thread, whose heap it is not
                LENT.lock().unwrap().push((b, tag));
            }
            n += 1;
        }
        if n.is_multiple_of(50) {
            for (b, tag) in std::mem::take(&mut *LENT.lock().unwrap()) {
                assert!(
                    b.iter().all(|w| *w == tag),
                    "a block another thread wrote to"
                );
            }
        }
    }
    for (b, tag) in live {
        assert!(
            b.iter().all(|w| *w == tag),
            "a block another thread wrote to"
        );
    }
    n
}

type Lent = Vec<(Box<[u64]>, u64)>;

/// Blocks for another thread to free. (std's lock, each held for a push or a take: a session stopped
/// inside it would hold it, which is [`a_wait_for_what_a_stopped_session_holds_ends_the_process`]'s
/// case, so the sessions that are stopped lend none.)
static LENT: std::sync::Mutex<Lent> = std::sync::Mutex::new(Vec::new());

#[global_allocator]
static GLOBAL: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;

/// spec 044 FR10: a session stopped at any instruction leaves the others right. 300 sessions that do
/// nothing but allocate and free are stopped by a signal at a random moment, most of them inside
/// the allocator, while 8 others allocate, lend each other blocks to free and check every block they
/// free; then a session allocates 1 GiB. Nobody adopts a heap a stopped thread left. (One that's inside
/// the C library just then goes on, and is stopped a moment later: there the process would end,
/// `slean_rt_core::stop`.)
#[test]
fn a_session_stopped_at_any_instruction_leaves_the_others_right() {
    if case().is_none() {
        let out = child(
            "a_session_stopped_at_any_instruction_leaves_the_others_right",
            "anywhere",
        );
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    // (inside one of the allocator's locks the process would end: a moment later, then)
    interrupt::does(|| {
        if !slean_rt_core::alloc::locked_here() {
            slean_base::panic::abort()
        }
    });
    let stop = Arc::new(AtomicBool::new(false));
    let others: Vec<_> = (0..8)
        .map(|i| {
            let stop = stop.clone();
            std::thread::spawn(move || {
                run_apart(&Session::new(), move || churn(0x9E37 + i, &stop)).unwrap()
            })
        })
        .collect();
    /// The victim's thread, which never ends: it allocates until it is stopped, and stays where it was then.
    static VICTIM: std::sync::Mutex<Option<Arc<interrupt::Me>>> = std::sync::Mutex::new(None);
    let mut stopped = 0;
    for i in 0..300u64 {
        let aim = std::thread::spawn(move || {
            let who = || VICTIM.lock().unwrap().clone();
            let victim = loop {
                if let Some(victim) = who() {
                    break victim;
                }
                std::hint::spin_loop();
            };
            // up to 200 µs into its work
            let until = Instant::now() + Duration::from_nanos((i * 7919) % 200_000);
            while Instant::now() < until {
                std::hint::spin_loop();
            }
            while who().is_some() {
                interrupt::interrupts(&victim);
                std::thread::sleep(Duration::from_micros(50));
            }
        });
        let r = run_apart(&Session::new(), move || {
            *VICTIM.lock().unwrap() = Some(Arc::new(interrupt::me()));
            let mut live: Vec<Vec<u64>> = Vec::new();
            let mut k = i;
            loop {
                live.push(vec![k; 1 + (k % 90) as usize]);
                if live.len() > 64 {
                    live.swap_remove((k * 31 % 64) as usize);
                }
                k += 1;
            }
        });
        assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)), "{i}");
        *VICTIM.lock().unwrap() = None;
        stopped += 1;
        aim.join().unwrap();
    }
    stop.store(true, Ordering::Relaxed);
    let freed: Vec<_> = others.into_iter().map(|t| t.join().unwrap()).collect();
    assert!(
        freed.iter().all(|r| matches!(r, Ok(n) if *n > 1000)),
        "{freed:?}"
    );
    let r = run_apart(&Session::new(), || {
        let blocks: Vec<Vec<u64>> = (0..200_000u64).map(|i| vec![i; 650]).collect();
        blocks
            .iter()
            .zip(0..)
            .all(|(b, i)| b.iter().all(|w| *w == i))
    });
    assert_eq!(r.unwrap(), Ok(true));
    assert_eq!(stopped, 300);
    end();
}

/// The memory the process holds of its own, in MiB.
fn held_mib() -> u64 {
    slean_base::mem::held().own >> 20
}

/// `f` 512 MiB down the calling thread's stack.
#[inline(never)]
fn far_down(left: u64, f: &mut dyn FnMut()) {
    let mut a = [left; 1 << 13];
    std::hint::black_box(&mut a);
    if left == 0 {
        f()
    } else {
        far_down(left - 1, f)
    }
    std::hint::black_box(&a);
}

/// spec 044 FR10: 12 sessions that overflow their stacks of 1 GiB leave less than 1 GiB behind. A
/// scope's helper goes on reading what the thread that overflowed lent it from the middle of its
/// stack, and so does a thread that was lent a function.
#[test]
fn a_stopped_thread_s_stack_gives_its_memory_back() {
    let test = "a_stopped_thread_s_stack_gives_its_memory_back";
    if case().is_none() {
        let out = child(test, "stacks");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    for _ in 0..12 {
        let r = run_apart(&Session::new(), || fail("overflow"));
        assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)));
    }
    let until = Instant::now() + Duration::from_secs(30);
    while held_mib() > 1024 {
        assert!(Instant::now() < until, "{} MiB held", held_mib());
        std::thread::sleep(Duration::from_millis(10));
    }
    static STOPPED: AtomicBool = AtomicBool::new(false);
    static HAS_READ: AtomicBool = AtomicBool::new(false);
    let r = run_apart(&Session::new(), || {
        far_down(8192, &mut || {
            let lent = [7u64; 4096];
            slean_base::sync::scope(|s| {
                s.spawn(|| {
                    // (as long as it's there, and for a while after that)
                    let mut since = Instant::now();
                    while since.elapsed() < Duration::from_millis(200) {
                        assert!(lent.iter().all(|x| *x == 7), "what a scope lent is gone");
                        if !STOPPED.load(Ordering::Relaxed) {
                            since = Instant::now();
                        }
                        std::thread::yield_now();
                    }
                    HAS_READ.store(true, Ordering::Relaxed);
                });
                fail("overflow")
            })
        })
    });
    assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)));
    while held_mib() > 1024 {
        assert!(Instant::now() < until, "{} MiB held", held_mib());
        std::thread::sleep(Duration::from_millis(10));
    }
    STOPPED.store(true, Ordering::Relaxed);
    while !HAS_READ.load(Ordering::Relaxed) {
        assert!(Instant::now() < until, "the helper stopped");
        std::thread::sleep(Duration::from_millis(10));
    }
    // the same of a function that it lent to a thread that was there before (spec 010 FR116)
    static LOAN: std::sync::Mutex<Option<Arc<slean_os::lend::Loan<bool>>>> =
        std::sync::Mutex::new(None);
    static CALLS: AtomicU64 = AtomicU64::new(0);
    // (those that began once the owner was stopped and had given its stack back)
    static AFTER: AtomicU64 = AtomicU64::new(0);
    static GAVE_BACK: AtomicBool = AtomicBool::new(false);
    std::thread::spawn(|| {
        while AFTER.load(Ordering::Relaxed) < 1000 {
            let after = GAVE_BACK.load(Ordering::Acquire);
            let loan = LOAN.lock().unwrap().clone();
            if let Some(inside) = loan.as_ref().and_then(|l| l.enter()) {
                inside.call(&true);
                CALLS.fetch_add(1, Ordering::Relaxed);
                AFTER.fetch_add(u64::from(after), Ordering::Relaxed);
            }
        }
    });
    let r = run_apart(&Session::new(), || {
        // (64 MiB down: what's above stays)
        far_down(1024, &mut || {
            let lent = [7u64; 4096];
            let f = |_: &bool| assert!(lent.iter().all(|x| *x == 7), "what was lent is gone");
            slean_os::lend::lend(&f, |loan| {
                *LOAN.lock().unwrap() = Some(loan.clone());
                while CALLS.load(Ordering::Relaxed) == 0 {
                    std::thread::yield_now();
                }
                fail("overflow")
            })
        })
    });
    assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)));
    while held_mib() > 1024 {
        assert!(Instant::now() < until, "{} MiB held", held_mib());
        std::thread::sleep(Duration::from_millis(10));
    }
    GAVE_BACK.store(true, Ordering::Release);
    while AFTER.load(Ordering::Relaxed) < 1000 {
        assert!(Instant::now() < until, "nobody calls it any more");
        std::thread::sleep(Duration::from_millis(10));
    }
    end();
}

/// `OTHERS` bytes, each 7, above the calling thread's stack or below it, and still further away a stack on which its signals' handlers run.
#[cfg(unix)]
fn others_beside(is_above: bool) -> &'static [u8] {
    let own = slean_os::stack().expect("the system says");
    let all = mapped_beside(own, is_above, OTHERS + ROOM);
    let (others, room) = if is_above {
        all.split_at_mut(OTHERS)
    } else {
        let (room, others) = all.split_at_mut(ROOM);
        (others, room)
    };
    handles_signals_in(room);
    others
}

/// The same where a handler runs on the thread's own stack.
#[cfg(windows)]
fn others_beside(_: bool) -> &'static [u8] {
    vec![7; OTHERS].leak()
}

const OTHERS: usize = 32 << 20;
#[cfg(unix)]
const ROOM: usize = 64 << 10;

/// `len` bytes of the system's own, each 7, that lie above the stack of `size` bytes at `low` or below it. (Where the system puts them is its own matter. Linux takes the place that it's asked for if there's room, and
/// macOS the first that has it, wherever it's asked. So what lies on the other side is kept until something doesn't.)
#[cfg(unix)]
fn mapped_beside((low, size): (usize, usize), is_above: bool, len: usize) -> &'static mut [u8] {
    let (new, may) = (
        libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
        libc::PROT_READ | libc::PROT_WRITE,
    );
    let mut others = Vec::new();
    let found = (0..4096).find_map(|n| {
        // (beside the stack's guard)
        let far = (1 << 20) + n * (64 << 20);
        let near = if is_above {
            low + size + far
        } else {
            low.saturating_sub(far + len)
        };
        // SAFETY: a new mapping, wherever that is.
        let at = unsafe { libc::mmap(near as *mut _, len, may, new, -1, 0) };
        assert_ne!(at, libc::MAP_FAILED);
        let fits = if is_above {
            at.addr() >= low + size
        } else {
            at.addr() + len <= low
        };
        if !fits {
            others.push(at);
        }
        fits.then_some(at)
    });
    for at in others {
        // SAFETY: made above, and nobody has it.
        unsafe { libc::munmap(at, len) };
    }
    let at = found.expect("room beside the stack");
    // SAFETY: the mapping, which stays.
    let all = unsafe { std::slice::from_raw_parts_mut(at.cast::<u8>(), len) };
    all.fill(7);
    all
}

/// The calling thread's signal handlers run in `room`.
#[cfg(unix)]
fn handles_signals_in(room: &'static mut [u8]) {
    let stack = libc::stack_t {
        ss_sp: room.as_mut_ptr().cast(),
        ss_size: room.len(),
        ss_flags: 0,
    };
    // SAFETY: memory that stays, and that nobody else uses.
    assert_eq!(
        unsafe { libc::sigaltstack(&stack, std::ptr::null_mut()) },
        0
    );
}

/// spec 044 FR10: a thread that a session starts for itself, with a stack of its own (for a deep term, for what an import runs), overflows it. Its memory is
/// given back, and nobody else's: also where the signal's handler runs far above that stack or below it, with others' memory between the two.
#[test]
fn a_helper_that_overflows_leaves_others_memory_alone() {
    let test = "a_helper_that_overflows_leaves_others_memory_alone";
    if case().is_none() {
        let out = child(test, "helpers");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    const STACK: usize = 256 << 20;
    for (round, is_above) in [true, false, true, false].into_iter().enumerate() {
        let before = held_mib();
        let (says, others) = std::sync::mpsc::channel::<&'static [u8]>();
        let r = run_apart(&Session::new(), move || {
            slean_base::sync::scope(|s| {
                let run = slean_rt_core::session::carry(|| fail("overflow"));
                let thread = slean_base::thread::Builder::new().stack_size(STACK);
                let run = move || {
                    let _signals = slean_base::stack::started_with(STACK);
                    says.send(others_beside(is_above)).unwrap();
                    run()
                };
                thread.spawn_scoped(s, run).unwrap();
            });
        });
        assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)));
        let until = Instant::now() + Duration::from_secs(30);
        while held_mib() > before + 32 + 64 {
            let more = held_mib() - before - 32;
            assert!(Instant::now() < until, "{round}: {more} MiB held");
            std::thread::sleep(Duration::from_millis(10));
        }
        let are_there = others.recv().unwrap().iter().all(|x| *x == 7);
        assert!(are_there, "{round}: others' memory is gone");
    }
    end();
}

/// The low end of the calling thread's stack, as the system says now, and where the thread is on it.
fn system_stack_low() -> (usize, usize) {
    let here = 0_u8;
    let low = slean_os::stack().expect("the system says").0;
    (low, std::hint::black_box(&raw const here).addr())
}

/// spec 044 FR10: no thread is ever on the stack of one that was stopped: while and after 12 sessions
/// overflow theirs, `slean_base::stack::low`, by which the kernel's checker and the Meta engine
/// stop a recursion, is the system's answer for the stack the calling thread is on, or above that where a thread of slean's own ends its
/// stack earlier (spec 010 FR116). On the thread that overflows, on those that ran before and ask again, on new ones, and on the task threads.
#[test]
fn each_thread_has_its_own_stack_s_bound_whatever_threads_stopped() {
    use std::collections::BTreeSet;
    use std::sync::Mutex;
    use std::sync::mpsc::channel;
    fn right() -> usize {
        let (low, here) = system_stack_low();
        let first = slean_base::stack::low();
        assert!((low..here).contains(&first), "{low} {first} {here}");
        assert_eq!(slean_base::stack::low(), first);
        low
    }
    let test = "each_thread_has_its_own_stack_s_bound_whatever_threads_stopped";
    if case().is_none() {
        let out = child(test, "bounds");
        assert!(is_well(&out), "{out}");
        return;
    }
    start();
    // four threads that go on all the time, and ask after each session that stopped
    let mut going_on = Vec::new();
    for _ in 0..4 {
        let (ask, asked) = channel::<()>();
        let (say, said) = channel();
        std::thread::spawn(move || {
            let low = right();
            while asked.recv().is_ok() {
                assert_eq!(right(), low);
                say.send(low).unwrap();
            }
        });
        going_on.push((ask, said));
    }
    static STOPPED: Mutex<BTreeSet<usize>> = Mutex::new(BTreeSet::new());
    static IN_A_TASK: AtomicU64 = AtomicU64::new(0);
    let task = |f: fn()| {
        // SAFETY: an owned closure at the default priority; the task's value is read once it is
        // there, and the task released.
        unsafe {
            use slean_rt_core::lean::*;
            let t = slean_rt_core::task::lean_task_spawn_core(closure(f), 0, false);
            slean_rt_core::task::lean_task_get(t);
            lean_dec(t);
        }
    };
    let overflow: fn() = || {
        assert!(STOPPED.lock().unwrap().insert(right()));
        fail("overflow")
    };
    for n in 1..=12 {
        // (on the session's own thread, and on a task's)
        let r = run_apart(&Session::new(), move || {
            if n % 2 == 0 {
                overflow()
            } else {
                task(overflow)
            }
        });
        assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)));
        let theirs = STOPPED.lock().unwrap().clone();
        assert_eq!(theirs.len(), n);
        for (ask, said) in &going_on {
            ask.send(()).unwrap();
            assert!(!theirs.contains(&said.recv().unwrap()));
        }
        // (one after the other: the second is often on the stack the first gave back)
        for _ in 0..2 {
            let low = run_apart(&Session::new(), right).unwrap().unwrap();
            assert!(!theirs.contains(&low));
        }
        task(|| IN_A_TASK.store(right() as u64, Ordering::Relaxed));
        assert!(!theirs.contains(&(IN_A_TASK.load(Ordering::Relaxed) as usize)));
    }
    end();
}

/// spec 044 FR42: a session stopped while it holds a lock another needs would leave that one waiting
/// for ever: the process ends, within seconds of the first wait of ten, saying why. A session that
/// sleeps, waits for a program or computes for longer than that, holding nothing, ends nothing. One whose run had left the process, and whose thread
/// stopped on its way out, is a stopped one as well.
#[test]
fn a_wait_for_what_a_stopped_session_holds_ends_the_process() {
    static LOCK: slean_base::sync::Mutex<u32> = slean_base::sync::Mutex::new(0);
    const TEST: &str = "a_wait_for_what_a_stopped_session_holds_ends_the_process";
    let test = TEST;
    let Some(how) = case() else {
        let quiet = std::thread::spawn(move || child(test, "quiet"));
        let left = std::thread::spawn(move || child(test, "held, and left"));
        for out in [child(test, "held"), left.join().unwrap()] {
            assert!(out.contains("a thread has waited 10 seconds"), "{out}");
            assert!(!out.contains("all well"), "{out}");
            assert!(ended(&out, ABORT), "{out}");
        }
        let out = quiet.join().unwrap();
        assert!(is_well(&out), "{out}");
        return;
    };
    if how == "sleeps" {
        return std::thread::sleep(Duration::from_secs(15));
    }
    start();
    let (held, leaves) = (how != "quiet", how == "held, and left");
    let (tell, is_told) = std::sync::mpsc::channel();
    let session = Session::new();
    session.shares_process(leaves);
    let r = run_apart(&session, move || {
        let _held = held.then(|| LOCK.lock().unwrap());
        if leaves {
            assert!(slean_rt_core::session::leave("a test"));
            is_told.recv().unwrap();
        }
        fail("abort")
    });
    let ended = if leaves {
        Ended::Left
    } else {
        Ended::Stopped(ABORTED)
    };
    assert_eq!(r.unwrap(), Err(ended));
    let _ = tell.send(());
    if held {
        let _ = run_apart(&Session::new(), || *LOCK.lock().unwrap());
    } else {
        let run = |f: fn()| std::thread::spawn(move || run_apart(&Session::new(), f));
        let threads = [
            run(|| std::thread::sleep(Duration::from_secs(15))),
            // (a program that it waits for)
            run(|| assert!(child(TEST, "sleeps").ends_with(": 0"))),
            run(|| {
                let until = Instant::now() + Duration::from_secs(15);
                while Instant::now() < until {
                    drop(std::hint::black_box(LOCK.lock().unwrap()));
                }
            }),
        ];
        for t in threads {
            assert_eq!(t.join().unwrap().unwrap(), Ok(()));
        }
    }
    end();
}

/// The bytes left of the calling thread's stack.
fn stack_left() -> usize {
    let here = 0u8;
    (&raw const here).addr() - slean_base::stack::low()
}

/// Runs `f` about `left` bytes before the end of the stack.
#[inline(never)]
fn near_the_end(left: usize, f: &mut dyn FnMut()) {
    #[inline(never)]
    fn frame<const N: usize>(left: usize, f: &mut dyn FnMut()) {
        let mut a = [left; N];
        std::hint::black_box(&mut a);
        near_the_end(left, f);
        std::hint::black_box(&a);
    }
    match stack_left() - left {
        3_000_000.. => frame::<{ 1 << 17 }>(left, f),
        8_192.. => frame::<400>(left, f),
        1_024.. => frame::<32>(left, f),
        _ => f(),
    }
}

/// Overflows the stack while it is written out.
struct Overflows;
impl std::fmt::Display for Overflows {
    fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result {
        fail("overflow");
        Ok(())
    }
}

/// The task of a timer of 1 ms.
fn fires() -> *mut slean_rt_core::lean::lean_object {
    use slean_rt_core::lean::*;
    use slean_rt_core::uv::timer::{lean_uv_timer_mk, lean_uv_timer_next};
    // SAFETY: the timer's entries as their Lean signatures declare them, each result's value taken with a
    // reference of its own.
    unsafe {
        let value = |r: *mut lean_object| {
            let v = lean_io_result_get_value(r);
            lean_inc(v);
            v
        };
        let timer = value(lean_uv_timer_mk(1, 0));
        slean_rt_core::task::lean_io_promise_result_opt(value(lean_uv_timer_next(timer)))
    }
}

/// spec 044 FR10, FR42: a thread that stops while it holds what others wait for unseen ends the process:
/// std's lock around a backtrace, which the last kilobytes of a stack don't suffice for, or around
/// the process's standard error. Otherwise only the session ends, and the next one that panics is
/// done within seconds. Never does one wait for ever. What a session's code does the moment a timer
/// fires isn't done by the event loop's thread (FR44): it ends its session alone, and the next one's
/// timers fire.
#[test]
fn a_thread_that_stops_with_a_lock_nobody_sees_ends_the_process() {
    let test = "a_thread_that_stops_with_a_lock_nobody_sees_ends_the_process";
    let Some(how) = case() else {
        let ends = |out: &str| ended(out, ABORT) && !out.contains("all well");
        let goes_on = is_well;
        // (Windows leaves some 64 KiB of a stack to whoever is told that it has run over)
        let kib = [
            1, 2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 32, 48, 64, 72, 78, 84, 128, 256,
        ];
        let outs = kib.map(|kib| child(test, &kib.to_string()));
        for (kib, out) in kib.iter().zip(&outs) {
            assert!(ends(out) || goes_on(out), "{kib} KiB left: {out}");
        }
        assert!(outs.iter().any(|out| ends(out)));
        let last = outs.last().unwrap();
        assert!(goes_on(last), "256 KiB left: {last}");
        let out = child(test, "stderr");
        assert!(ends(&out), "stderr: {out}");
        // ("text": formatted before the lock is taken)
        for how in ["text", "loop"] {
            let out = child(test, how);
            assert!(goes_on(&out), "{how}: {out}");
        }
        return;
    };
    start();
    let r = run_apart(&Session::new(), move || match how.as_str() {
        "stderr" => {
            let _held = slean_base::sync::unseen();
            let mut err = std::io::stderr().lock();
            let _ = std::io::Write::write_fmt(&mut err, format_args!("{Overflows}"));
        }
        "text" => slean_base::eprintln!("{Overflows}"),
        "loop" => {
            use slean_rt_core::lean::*;
            // what is done the moment the timer fires
            unsafe extern "C-unwind" fn overflows(
                _: lean_obj_arg,
                _: lean_obj_arg,
            ) -> lean_obj_res {
                fail("overflow");
                Owned::io_unit().into_raw()
            }
            // SAFETY: the task of a timer, mapped with a closure of two arguments.
            unsafe {
                let f = lean_alloc_closure(overflows as *mut core::ffi::c_void, 2, 0);
                slean_rt_core::task::lean_io_map_task(f, fires(), lean_box(0), 1);
            }
            std::thread::sleep(Duration::from_secs(60));
        }
        kib => {
            let left = kib.parse::<usize>().unwrap() * 1024;
            near_the_end(left, &mut || panic!("near the end"))
        }
    });
    assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)));
    let next = std::thread::spawn(|| {
        let next = || {
            // SAFETY: a task of its own, waited for.
            unsafe { slean_rt_core::task::lean_task_get(fires()) };
            fail("panic")
        };
        run_apart(&Session::new(), next).unwrap()
    });
    let until = Instant::now() + Duration::from_secs(30);
    while !next.is_finished() {
        assert!(Instant::now() < until, "the next session waits");
        std::thread::sleep(Duration::from_millis(5));
    }
    assert_eq!(next.join().unwrap(), Err(Ended::Stopped(ABORTED)));
    end();
}

/// spec 010 FR116, spec 044 FR10: once a run was stopped nobody waits for the rest of it, so what its other helpers are still at takes no place: the next run has
/// as much help as if they weren't there.
#[test]
fn what_a_stopped_run_is_still_at_takes_no_place() {
    use slean_base::desks::each;
    let test = "what_a_stopped_run_is_still_at_takes_no_place";
    if case().is_none() {
        let out = child(test, "all");
        assert!(out.contains("all well"), "{out}");
        return;
    }
    start();
    slean_base::concurrency::set_budget(5);
    let r = run_apart(&Session::new(), || {
        let (me, begun) = (std::thread::current().id(), AtomicU64::new(0));
        each(8, |_| {
            if std::thread::current().id() == me {
                while begun.load(Ordering::SeqCst) < 4 {
                    std::thread::yield_now();
                }
            } else if begun.fetch_add(1, Ordering::SeqCst) == 3 {
                fail("overflow");
            } else {
                std::thread::sleep(Duration::from_secs(1000));
            }
        });
    });
    assert_eq!(r.unwrap(), Err(Ended::Stopped(ABORTED)));
    // five that wait for each other, as many as the process has
    let (begun, from) = (AtomicU64::new(0), Instant::now());
    let on = each(5, |_| {
        begun.fetch_add(1, Ordering::SeqCst);
        while begun.load(Ordering::SeqCst) < 5 && from.elapsed() < Duration::from_secs(10) {
            std::thread::sleep(Duration::from_millis(1));
        }
        std::thread::current().id()
    });
    let threads: std::collections::HashSet<_> = on.iter().collect();
    println!("{} threads came to the next run", threads.len());
    assert_eq!(threads.len(), 5);
    // and no more than that: whoever waited in a run that was stopped had lent its place to another thread, and that's over as well
    for _ in 0..20 {
        let r = run_apart(&Session::new(), || {
            let (me, is_there) = (std::thread::current().id(), AtomicBool::new(false));
            each(2, |_| {
                if std::thread::current().id() == me {
                    while !is_there.load(Ordering::Acquire) {
                        std::thread::yield_now();
                    }
                } else {
                    is_there.store(true, Ordering::Release);
                    // (until the run's own thread waits for this)
                    std::thread::sleep(Duration::from_millis(20));
                    fail("internal");
                }
            });
        });
        assert!(matches!(r.unwrap(), Err(Ended::Stopped(_))));
    }
    let (now, most) = (AtomicU64::new(0), AtomicU64::new(0));
    each(400, |_| {
        most.fetch_max(now.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
        std::thread::sleep(Duration::from_millis(1));
        now.fetch_sub(1, Ordering::SeqCst);
    });
    println!("{most:?} threads at once after 20 more that were stopped");
    assert_eq!(most.into_inner(), 5);
    end();
}
