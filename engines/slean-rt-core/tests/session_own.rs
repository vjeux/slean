//! What a process has one of, for a run that shares its process with others (spec 044 FR7, FR9, FR43, FR44, FR48,
//! FR49).
//! Each test is a child process, whose sessions are its own.
#![cfg(all(feature = "abi", unix))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::frame::Owned;
use slean_rt_core::lean::*;
use slean_rt_core::session::{self, Ended, Session};
use slean_rt_core::stop::{Stop, run_apart};
use slean_rt_core::{io, uv};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// `test` of this binary, to run as a child.
fn child(test: &str) -> std::process::Command {
    let mut c = std::process::Command::new(std::env::current_exe().unwrap());
    c.args(["--exact", test, "--nocapture", "--test-threads=1"]);
    c.env("SLEAN_OWN_CASE", "1");
    c
}

/// Runs `test` of this binary, whose body is `body`, as a child.
fn in_a_child(test: &str, body: impl FnOnce()) {
    if std::env::var_os("SLEAN_OWN_CASE").is_some() {
        // SAFETY: once, before any Lean code runs in this process.
        unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
        session::enable();
        session::freeze();
        slean_rt_core::own_pid::set_idle(|| std::process::Command::new("cat"));
        slean_rt_core::task::lean_init_task_manager_using(1);
        body();
        println!("all well");
        slean_rt_core::ending::process_exit(0);
    }
    let out = child(test).output().unwrap();
    let (said, erred) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        said.contains("all well") && out.status.success() && !erred.contains("after it left"),
        "{said}{erred}\n{}",
        out.status
    );
}

/// A session of a run that shares the process.
fn sharing(may_leave: bool) -> Arc<Session> {
    let s = Session::new();
    s.shares_process(may_leave);
    s
}

/// spec 010 FR116, spec 031 FR66: with one thread for everything, a module's run goes on that a piece of work waits for. The piece's thread says once more that it has a place, as
/// Lake does for a module: it has one, and the run's thread has that meanwhile.
#[test]
fn a_run_in_a_piece_goes_on_with_one_thread() {
    in_a_child("a_run_in_a_piece_goes_on_with_one_thread", || {
        use slean_base::desks::{self, Kind};
        let run = || desks::occupies(|| run_apart(&sharing(false), || 7).unwrap().ok());
        for _ in 0..3 {
            let piece = desks::later(Kind::default(), run);
            let start = Instant::now();
            // (this thread only looks)
            desks::rests(|| {
                while !piece.is_over() {
                    assert!(start.elapsed() < Duration::from_secs(20), "nobody began it");
                    std::thread::sleep(Duration::from_millis(1));
                }
            });
            assert_eq!(piece.try_get(), Some(Some(7)));
        }
    });
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("slean-own-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

/// `IO.FS.createDir path`: whether it did.
fn create_dir(path: &Path) -> bool {
    let path = Owned::string(path.as_os_str().as_encoded_bytes()).into_raw();
    // SAFETY: a string this owns, lent and released; the result is owned.
    unsafe {
        let r = io::lean_io_create_dir(path);
        lean_dec(path);
        let ok = lean_io_result_is_ok(r);
        lean_dec(r);
        ok
    }
}

/// Waits until `done`, for 20 seconds at most: whether it was.
fn wait(done: impl Fn() -> bool) -> bool {
    let until = Instant::now() + Duration::from_secs(20);
    while !done() && Instant::now() < until {
        std::thread::sleep(Duration::from_millis(5));
    }
    done()
}

/// spec 044 FR48: a run that needs what belongs to a process leaves the one it shares while it has
/// changed nothing: its host hears of it at once, even when its code goes on for ever, and nothing it
/// does afterwards changes anything, nor is it seen: what the runtime itself writes to its standard
/// error (an exception nobody caught) goes nowhere either, as the session keeps what it has until its
/// code has returned. One that changed something stays, one that is about to write its result, one
/// that made a temporary file, one whose host can't run it elsewhere, and one that has its process
/// to itself.
#[test]
fn a_run_leaves_while_it_has_changed_nothing() {
    in_a_child("a_run_leaves_while_it_has_changed_nothing", || {
        let dir = scratch("leaves");
        let s = sharing(true);
        let captured = std::fs::File::create(scratch("error")).unwrap();
        s.capture(2, captured.into()).unwrap();
        let gone = Arc::downgrade(&s);
        let late = dir.clone();
        static MADE: AtomicBool = AtomicBool::new(true);
        static WRITES: AtomicBool = AtomicBool::new(true);
        static ENDS: AtomicBool = AtomicBool::new(false);
        let r = run_apart(&s, move || {
            assert!(session::leave("a test") && session::leave("a test"));
            MADE.store(create_dir(&late), Ordering::Relaxed);
            WRITES.store(session::writes_result(), Ordering::Relaxed);
            while !ENDS.load(Ordering::Relaxed) {
                std::thread::sleep(Duration::from_millis(1));
            }
            // (to the process's standard error, had the session let go of its own)
            // SAFETY: an owned result that holds an error, lent and released.
            unsafe {
                let r = Owned::io_user_error("said after it left").into_raw();
                io::lean_io_result_show_error(r);
                lean_dec(r);
            }
        });
        assert_eq!(r.unwrap(), Err(Ended::Left));
        ENDS.store(true, Ordering::Relaxed);
        drop(s);
        assert!(
            wait(|| gone.upgrade().is_none()),
            "the session is let go of"
        );
        assert!(!MADE.load(Ordering::Relaxed) && !WRITES.load(Ordering::Relaxed));
        assert!(!dir.exists());

        type Before = fn(&Path);
        let stays: [(&str, bool, Before); 5] = [
            ("changed", true, |dir| assert!(create_dir(dir))),
            ("result", true, |_| assert!(session::writes_result())),
            ("temporary", true, |_| {
                // SAFETY: the result, a new directory's path, is owned.
                unsafe {
                    let r = io::lean_io_create_tempdir();
                    assert!(lean_io_result_is_ok(r));
                    let path = Owned::from_raw(r);
                    drop(path);
                }
            }),
            ("host", false, |_| ()),
            ("alone", false, |_| ()),
        ];
        for (name, may_leave, before) in stays {
            let dir = scratch(name);
            let s = if name == "alone" {
                Session::new()
            } else {
                sharing(may_leave)
            };
            let at = dir.clone();
            let r = run_apart(&s, move || {
                before(&at);
                (session::leave("a test"), session::shares_process())
            });
            assert_eq!(r.unwrap(), Ok((false, name != "alone")), "{name}");
            let _ = std::fs::remove_dir_all(&dir);
        }
    });
}

/// How large a stack the threads of the calling thread's run have, and how much a recursion here may use of the calling one's, in MiB. (Whole ones:
/// some frames lie above.)
fn stacks() -> (usize, usize) {
    let left = slean_base::stack::left() + slean_base::stack::MARGIN;
    let mib = |bytes: usize| (bytes + (1 << 19)) >> 20;
    (mib(slean_rt_core::init::thread_stack_size()), mib(left))
}

/// What the process's threads have, and what a run asks for that has less.
const WHOLE: usize = 1024;
const PART: usize = 200;

/// What the threads of the two runs of [`a_run_has_the_stacks_that_it_asks_for`] have, each time that it isn't what they should. (An assertion on the
/// one worker there is would end it, and nobody would come back.)
static WRONG: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// (A thread that asks for the whole can have more: glibc gives it the stack of one that has just ended, up to four times as large.)
#[track_caller]
fn should_have(mib: usize) {
    let (at, has) = (std::panic::Location::caller().line(), stacks());
    let enough = has.1 == mib || mib >= WHOLE && has.1 > mib;
    if has.0 != mib || !enough {
        WRONG
            .lock()
            .unwrap()
            .push(format!("{at}: {has:?}, not {mib}"));
    }
}

fn has_the_whole() {
    should_have(WHOLE);
}

fn has_a_part() {
    should_have(PART);
}

/// `lean --tstack`.
fn ask_for_stacks(bytes: usize) {
    slean_rt_core::init::told_stack_size(bytes);
}

/// `setThreadStackSize`, as Lean code calls it.
fn code_asks_for_stacks(mib: usize) {
    // SAFETY: no object goes in, and a scalar comes out.
    let r = unsafe { slean_rt_core::init::lean_internal_set_thread_stack_size(mib << 20) };
    assert_eq!(r, lean_box(0));
}

/// spec 044 FR57: what a run's code asks for, the threads of its dedicated tasks get that start from then on, and no other: less than the
/// process gives them, and more than `lean` was told or than they have at all. What it leaves behind, no other run finds. Its
/// other tasks have what the run began with, as in stock Lean, whose workers keep the stack that they were started with.
#[test]
fn what_a_runs_code_asks_for_its_own_threads_get() {
    in_a_child("what_a_runs_code_asks_for_its_own_threads_get", || {
        const LARGE: usize = 3000;
        fn has_the_large() {
            should_have(LARGE);
            // (a run that this thread works for in between has what any thread gives it, and can't have more than there is)
            assert_eq!(sharing(true).run(|| code_asks_for_stacks(1)), Ok(()));
            should_have(LARGE);
        }
        let by_itself: fn() = || {
            has_the_whole();
            on_the_worker(has_the_whole);
            in_a_task(9, has_the_whole);
            code_asks_for_stacks(LARGE);
            in_a_task(9, has_the_large);
            code_asks_for_stacks(PART);
            in_a_task(9, has_a_part);
            on_the_worker(has_the_whole);
            has_the_whole();
        };
        for _ in 0..2 {
            assert_eq!(run_apart(&sharing(true), by_itself).unwrap(), Ok(()));
        }
        // one whose `lean` was told of a part, and whose code asks for more
        let r = run_apart(&sharing(true), || {
            ask_for_stacks(PART << 20);
            code_asks_for_stacks(LARGE);
            in_a_task(9, has_the_large);
            on_the_worker(has_a_part);
        });
        assert_eq!(r.unwrap(), Ok(()));
        // (Lake's own code: a session, too)
        let lakes = Session::new();
        assert_eq!(lakes.run(|| code_asks_for_stacks(PART)), Ok(()));
        in_a_task(9, has_the_whole);
        // a `lean` by itself, as the editor's worker is one: no session, and the same
        code_asks_for_stacks(PART);
        in_a_task(9, has_a_part);
        on_the_worker(has_the_whole);
        // (and no run beside it finds that)
        assert_eq!(run_apart(&sharing(true), by_itself).unwrap(), Ok(()));
        code_asks_for_stacks(LARGE);
        in_a_task(9, || should_have(LARGE));
        // and whoever starts later has that much, the workers too, whatever is asked for after it
        code_asks_for_stacks(PART);
        in_a_task(9, has_a_part);
        assert_eq!(stacks().0, LARGE);
        assert_eq!(*WRONG.lock().unwrap(), Vec::<String>::new());
    });
}

/// spec 044 FR57: a run that asks for smaller stacks (`lean --tstack`) has them in the process that it shares: on the one worker there is, on a
/// thread of a task's own, and for a task that runs in the middle of another. What runs beside it on the same threads has all of theirs,
/// before, in the middle of it and afterwards. One that asks for larger ones than there are leaves.
#[test]
fn a_run_has_the_stacks_that_it_asks_for() {
    in_a_child("a_run_has_the_stacks_that_it_asks_for", || {
        fn on_its_own(f: fn()) {
            in_a_task(9, f);
        }
        // (a task of another run in the middle of one of this run's, which waits for it here)
        fn another_s() {
            has_a_part();
            let r = run_apart(&sharing(true), || {
                has_the_whole();
                on_its_own(has_the_whole);
            });
            assert_eq!(r.unwrap(), Ok(()));
            has_a_part();
        }
        // (and one that this very thread runs: `sync` ones do, and what a run gives another by `bind`)
        fn within() {
            has_a_part();
            let whole = sharing(true);
            assert_eq!(whole.run(has_the_whole), Ok(()));
            has_a_part();
        }
        const MIB: usize = 1 << 20;
        let r = run_apart(&sharing(true), || {
            has_the_whole();
            on_the_worker(has_the_whole);
            let r = run_apart(&sharing(true), || {
                ask_for_stacks(PART * MIB);
                for on in [on_the_worker, on_its_own] {
                    on(has_a_part);
                    on(another_s);
                    on(within);
                }
                session::writes_result()
            });
            assert_eq!(r.unwrap(), Ok(true));
            on_the_worker(has_the_whole);
            on_its_own(has_the_whole);
            has_the_whole();
        });
        assert_eq!(r.unwrap(), Ok(()));
        // (as much as there is, and more than that)
        let r = run_apart(&sharing(true), || {
            ask_for_stacks(WHOLE * MIB);
            on_the_worker(has_the_whole);
        });
        assert_eq!(r.unwrap(), Ok(()));
        for more in [WHOLE * MIB + 1, usize::MAX] {
            let r = run_apart(&sharing(true), move || ask_for_stacks(more));
            assert_eq!(r.unwrap(), Err(Ended::Left), "{more}");
        }
        assert_eq!(*WRONG.lock().unwrap(), Vec::<String>::new());
        assert_eq!(stacks().0, WHOLE);
        // a process that nobody shares gets what it asks for
        ask_for_stacks(PART * MIB);
        assert_eq!(stacks().0, PART);
    });
}

/// spec 044 FR48, spec 014 FR31: a limit on the memory and an exit on panic are a process's: the run leaves for one, and the process that it shared
/// has neither.
#[test]
fn a_run_leaves_for_what_its_options_do_to_a_process() {
    use slean_rt_core::init::{lean_internal_set_max_memory, memory_limit};
    in_a_child("a_run_leaves_for_what_its_options_do_to_a_process", || {
        // SAFETY (both): no object goes in, and a scalar comes out.
        let limit = || {
            assert_eq!(
                unsafe { lean_internal_set_max_memory(4096 << 20) },
                lean_box(0)
            )
        };
        let exit = || {
            let r = unsafe { slean_rt_core::object::lean_internal_set_exit_on_panic(1) };
            assert_eq!(r, lean_box(0));
        };
        let r = run_apart(&sharing(true), limit);
        assert_eq!(r.unwrap(), Err(Ended::Left));
        let r = run_apart(&sharing(true), exit);
        assert_eq!(r.unwrap(), Err(Ended::Left));
        assert_eq!(memory_limit(), None);
        // (an exit on panic would end the process here)
        let r = run_apart(&sharing(true), || {
            // SAFETY: a static message.
            unsafe { slean_rt_core::object::lean_panic(c"a panic".as_ptr(), false) };
        });
        assert_eq!(r.unwrap(), Ok(()));
        limit();
        assert_eq!(memory_limit(), Some(4096 << 20));
    });
}

fn process_id() -> u32 {
    // SAFETY: no argument.
    unsafe { io::lean_io_process_get_pid() }
}

/// spec 044 FR49: a run that can't leave has a process id that no other run has, that of a process which
/// is there as long as the run, and the run ends with it: killed, as its own process would be.
#[test]
fn a_run_s_process_id_is_its_own() {
    in_a_child("a_run_s_process_id_is_its_own", || {
        // SAFETY: asks whether there's such a process, and sends nothing.
        let exists = |id: u32| unsafe { libc::kill(id as i32, 0) } == 0;
        let ids = Mutex::new(Vec::new());
        for _ in 0..3 {
            let s = sharing(false);
            let id = run_apart(&s, move || (process_id(), exists(process_id())));
            let (id, there) = id.unwrap().unwrap();
            assert!(there && id != std::process::id(), "{id}");
            ids.lock().unwrap().push(id);
            // (the session is still held)
            assert!(wait(|| !exists(id)), "{id} ends with the run");
        }
        let killed = run_apart(&sharing(false), || {
            let id = process_id();
            // SAFETY: a signal to the process that stands for this run.
            unsafe { libc::kill(id as i32, libc::SIGKILL) };
            std::thread::sleep(Duration::from_secs(600));
        });
        assert_eq!(killed.unwrap(), Err(Ended::Stopped(Stop::Signal(9))));
        let own = run_apart(&Session::new(), process_id);
        assert_eq!(own.unwrap(), Ok(std::process::id()));
    });
}

/// spec 044 FR49: a run whose process was killed goes on until its code has returned, as one that left does, and until then its
/// session keeps what it has: a task that it makes afterwards and that waits for another runs once that one is done. (With no
/// task at work the session gave them all up, and its thread put a task into the list of one whose memory was free.)
#[test]
fn a_killed_run_keeps_its_tasks_until_its_code_returns() {
    use slean_rt_core::task;
    in_a_child(
        "a_killed_run_keeps_its_tasks_until_its_code_returns",
        || {
            static RAN: AtomicUsize = AtomicUsize::new(0);
            static RETURNED: AtomicBool = AtomicBool::new(false);
            const ROUNDS: usize = 3;
            let s = sharing(false);
            let gone = Arc::downgrade(&s);
            let killed = run_apart(&s, || {
                // SAFETY: a signal to the process that stands for this run.
                unsafe { libc::kill(process_id() as i32, libc::SIGKILL) };
                assert!(wait(session::over));
                for round in 1..=ROUNDS {
                    fn ran() {
                        RAN.fetch_add(1, Ordering::SeqCst);
                    }
                    // SAFETY: each object is made here, and given away or released once.
                    unsafe {
                        let p = task::lean_io_promise_new();
                        let result = task::lean_io_promise_result_opt(p);
                        let waits = task::lean_task_map_core(closure(ran), result, 0, false, false);
                        // (the only task of the session that runs ends)
                        on_the_worker(|| ());
                        std::thread::sleep(Duration::from_millis(50));
                        lean_dec(task::lean_io_promise_resolve(lean_box(0), p));
                        wait(|| RAN.load(Ordering::SeqCst) == round);
                        lean_dec(waits);
                        lean_dec(p);
                    }
                }
                RETURNED.store(true, Ordering::SeqCst);
            });
            assert_eq!(killed.unwrap(), Err(Ended::Stopped(Stop::Signal(9))));
            drop(s);
            assert!(wait(|| RETURNED.load(Ordering::SeqCst)) || RAN.load(Ordering::SeqCst) == 0);
            assert_eq!(RAN.load(Ordering::SeqCst), ROUNDS);
            assert!(
                wait(|| gone.upgrade().is_none()),
                "the session is let go of"
            );
        },
    );
}

/// spec 044 FR49: that process ends too when the build is killed, whatever program the build had started
/// goes on.
#[test]
fn the_process_of_a_run_s_id_ends_with_a_killed_build() {
    use std::io::BufRead as _;
    let test = "the_process_of_a_run_s_id_ends_with_a_killed_build";
    if std::env::var_os("SLEAN_OWN_CASE").is_some() {
        in_a_child(test, || {
            let _ = run_apart(&sharing(false), || {
                let id = process_id();
                let other = std::process::Command::new("sleep").arg("600").spawn();
                println!("\nprocesses {id} {}", other.unwrap().id());
                std::thread::sleep(Duration::from_secs(600));
            });
        });
    }
    /// Whether the process `id` runs. (One that ended stays until its new parent has asked for it, which can take its time in a container: Linux says so of it.)
    fn runs(id: &str) -> bool {
        if cfg!(not(target_os = "linux")) {
            // SAFETY: asks whether there's such a process, and sends nothing.
            return unsafe { libc::kill(id.parse().unwrap(), 0) } == 0;
        }
        let stat = std::fs::read_to_string(format!("/proc/{id}/stat")).unwrap_or_default();
        let state = stat.rsplit_once(") ").and_then(|(_, s)| s.chars().next());
        state.is_some_and(|s| s != 'Z' && s != 'X')
    }
    let mut build = child(test)
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let said = std::io::BufReader::new(build.stdout.take().unwrap()).lines();
    let ids = said
        .map_while(Result::ok)
        .find_map(|l| Some(l.strip_prefix("processes ")?.to_string()));
    let ids = ids.expect("the run said its id");
    let (id, other) = ids.split_once(' ').unwrap();
    assert!(runs(id) && runs(other));
    build.kill().unwrap();
    build.wait().unwrap();
    assert!(wait(|| !runs(id)), "{id} outlives the build");
    assert!(runs(other));
    // SAFETY: a signal to the program started above.
    unsafe { libc::kill(other.parse().unwrap(), libc::SIGKILL) };
}

/// A closure that runs `f` once (its argument the unit value), for a task.
fn closure(f: fn()) -> *mut lean_object {
    unsafe extern "C-unwind" fn run(f: *mut lean_object, _: *mut lean_object) -> *mut lean_object {
        // SAFETY: the address of a `fn()`, boxed below.
        let f: fn() = unsafe { std::mem::transmute(lean_unbox(f)) };
        f();
        lean_box(0)
    }
    // SAFETY: a closure of arity 2 with its first argument, a scalar.
    unsafe {
        let c = lean_alloc_closure(run as *mut std::ffi::c_void, 2, 1);
        lean_closure_set(c, 0, lean_box(f as usize));
        c
    }
}

/// Runs `f` as a task of the bound session, on the one worker there is, and waits for it.
fn on_the_worker(f: fn()) {
    in_a_task(0, f);
}

/// As [`on_the_worker`], in a task of priority `prio`: with 9 it has a thread of its own.
fn in_a_task(prio: u32, f: fn()) {
    // SAFETY: an owned closure; the task's value is read once it is there, and the task released.
    unsafe {
        let t = slean_rt_core::task::lean_task_spawn_core(closure(f), prio, false);
        slean_rt_core::task::lean_task_get(t);
        lean_dec(t);
    }
}

/// spec 044 FR4: what a session starts is the session's: a task, on the pool or on a thread of its own, one
/// that waits for another's value, a promise's continuation though another session resolves it, and a
/// thread that runs what [`session::carry`] gives it. The pool's thread, one here, has none once its
/// task has ended.
#[test]
fn what_a_session_starts_is_its_own() {
    use slean_rt_core::task::*;
    in_a_child("what_a_session_starts_is_its_own", || {
        static SEEN: Mutex<Vec<u64>> = Mutex::new(Vec::new());
        let note: fn() = || SEEN.lock().unwrap().push(session::bound_session_id());
        let seen = move |n: usize, own: u64| {
            assert!(wait(|| SEEN.lock().unwrap().len() == n));
            assert_eq!(std::mem::take(&mut *SEEN.lock().unwrap()), vec![own; n]);
        };
        const DEDICATED: u32 = 9;
        for with_session in [true, true, false] {
            let starts = move || {
                let own = session::bound_session_id();
                assert_eq!(own != 0, with_session);
                // SAFETY: owned closures, tasks and promises, each released once; the manager keeps the
                // tasks that nobody waits for.
                unsafe {
                    let first = lean_task_spawn_core(closure(note), 0, true);
                    for sync in [false, true] {
                        lean_inc(first);
                        lean_dec(lean_task_map_core(closure(note), first, 0, sync, true));
                    }
                    lean_dec(first);
                    lean_dec(lean_task_spawn_core(closure(note), DEDICATED, true));
                    seen(4, own);
                    let promise = lean_io_promise_new();
                    slean_rt_core::object::lean_mark_mt(promise);
                    let there = lean_io_promise_result_opt(promise);
                    lean_dec(lean_task_map_core(closure(note), there, 0, false, true));
                    let promise = promise as usize;
                    let other = std::thread::spawn(move || {
                        assert_eq!(session::bound_session_id(), 0);
                        lean_dec(lean_io_promise_resolve(
                            lean_box(0),
                            promise as *mut lean_object,
                        ));
                        lean_dec(promise as *mut lean_object);
                    });
                    other.join().unwrap();
                    seen(1, own);
                }
                std::thread::spawn(session::carry(move || note()))
                    .join()
                    .unwrap();
                seen(1, own);
            };
            if with_session {
                run_apart(&sharing(false), starts).unwrap().unwrap();
            } else {
                starts();
            }
            on_the_worker(note);
            seen(1, 0);
        }
    });
}

/// spec 044 FR6: a lock made before any session was (Lean has one, `eligibleHeaderDeclsMutex`) is each
/// session's own: what one holds for ever, another takes at once, and the process's own code too. The
/// threads of one session share it, and a lock that a session made is one lock wherever it goes.
#[test]
fn a_global_lock_is_each_session_s_own() {
    use slean_rt_core::mutex::*;
    in_a_child("a_global_lock_is_each_session_s_own", || {
        /// Each kind of lock: how one is made, taken, taken unless somebody has it, and let go.
        type Kind = (
            unsafe extern "C-unwind" fn() -> *mut lean_object,
            fn(usize),
            fn(usize) -> bool,
            fn(usize),
        );
        macro_rules! kind {
            ($new:ident, $lock:ident, $try:ident, $unlock:ident) => {{
                // SAFETY: a lock of this kind, alive to the end of the process.
                let kind: Kind = (
                    $new,
                    |l| unsafe {
                        $lock(l as *mut lean_object);
                    },
                    |l| unsafe { $try(l as *mut lean_object) != 0 },
                    |l| unsafe {
                        $unlock(l as *mut lean_object);
                    },
                );
                kind
            }};
        }
        let kinds = [
            kind!(
                lean_io_basemutex_new,
                lean_io_basemutex_lock,
                lean_io_basemutex_try_lock,
                lean_io_basemutex_unlock
            ),
            kind!(
                lean_io_baserecmutex_new,
                lean_io_baserecmutex_lock,
                lean_io_baserecmutex_try_lock,
                lean_io_baserecmutex_unlock
            ),
            kind!(
                lean_io_basesharedmutex_new,
                lean_io_basesharedmutex_write,
                lean_io_basesharedmutex_try_write,
                lean_io_basesharedmutex_unlock_write
            ),
        ];
        let make = |new: unsafe extern "C-unwind" fn() -> *mut lean_object| {
            // SAFETY: an owned object, never released, which threads share.
            unsafe {
                let l = new();
                slean_rt_core::object::lean_mark_mt(l);
                l as usize
            }
        };
        for (new, lock, try_lock, unlock) in kinds {
            let global = session::run_pristine_tracking(|| make(new));
            let elsewhere = move |l: usize| {
                let there = session::carry(move || try_lock(l));
                std::thread::spawn(there).join().unwrap()
            };
            for _ in 0..2 {
                let held = run_apart(&sharing(false), move || {
                    assert!(try_lock(global), "no other session holds it");
                    let own = make(new);
                    lock(own);
                    (elsewhere(global), elsewhere(own), own)
                });
                let (again, own_again, own) = held.unwrap().unwrap();
                assert!(!again && !own_again, "a lock is held");
                assert!(!try_lock(own), "it is held here too");
            }
            assert!(elsewhere(global), "no session holds the process's own");
            assert!(!elsewhere(global));
            let free = run_apart(&sharing(false), move || {
                lock(global);
                unlock(global);
                elsewhere(global)
            });
            assert!(free.unwrap().unwrap(), "let go");
        }
    });
}

/// spec 044 FR43: code of the process's own that loads a native library waits until the runs that share
/// the process are over, whose tasks go on meanwhile: it waits on the only worker, whose place another
/// waiting task was given already. None starts there from then on.
#[test]
fn a_library_of_the_process_waits_for_the_runs_that_share_it() {
    in_a_child(
        "a_library_of_the_process_waits_for_the_runs_that_share_it",
        || {
            static WAITS: AtomicBool = AtomicBool::new(false);
            static RAN: AtomicBool = AtomicBool::new(false);
            static LOADED: AtomicBool = AtomicBool::new(false);
            let place = session::share_process().expect("nothing is loaded yet");
            let loads = || {
                WAITS.store(true, Ordering::SeqCst);
                session::alone(|| {
                    assert!(RAN.load(Ordering::SeqCst));
                    LOADED.store(true, Ordering::SeqCst);
                });
            };
            let waits = || {
                slean_rt_core::task::blocking(|| {
                    assert!(wait(|| LOADED.load(Ordering::SeqCst)));
                });
            };
            // SAFETY: owned closures; the tasks are kept until they ended.
            let [waiter, loader] = unsafe {
                [waits, loads]
                    .map(|f: fn()| slean_rt_core::task::lean_task_spawn_core(closure(f), 0, false))
            };
            assert!(wait(|| WAITS.load(Ordering::SeqCst)));
            assert!(wait(|| session::share_process().is_none()));
            let run = run_apart(&sharing(false), || {
                on_the_worker(|| {
                    std::thread::sleep(Duration::from_millis(50));
                    RAN.store(true, Ordering::SeqCst);
                })
            });
            run.unwrap().unwrap();
            assert!(
                !LOADED.load(Ordering::SeqCst),
                "the run has its place still"
            );
            drop(place);
            // SAFETY: the owned tasks' values are read once they are there, and the tasks released.
            unsafe {
                for task in [loader, waiter] {
                    slean_rt_core::task::lean_task_get(task);
                    lean_dec(task);
                }
            }
            assert!(LOADED.load(Ordering::SeqCst) && session::share_process().is_none());
        },
    );
}

/// spec 044 FR7, FR9: the streams a task sets, and the heartbeats it counts, are those of its thread
/// in its own session: the next session's tasks, on the same worker, find their session's streams and
/// a count that starts over.
#[test]
fn what_a_task_sets_of_its_thread_stays_in_its_session() {
    in_a_child(
        "what_a_task_sets_of_its_thread_stays_in_its_session",
        || {
            static FIRST: AtomicU64 = AtomicU64::new(0);
            static NEXT: AtomicU64 = AtomicU64::new(0);
            static BEATS: AtomicU64 = AtomicU64::new(0);
            fn output() -> u64 {
                // SAFETY: an owned stream, released; its address is compared only.
                unsafe {
                    let o = io::lean_get_stdout();
                    lean_dec(o);
                    o as u64
                }
            }
            let run = |f: fn()| run_apart(&sharing(false), f).unwrap().unwrap();
            run(|| {
                on_the_worker(|| {
                    // SAFETY: a new object in place of a stream, which nothing writes to; what it
                    // replaces is released.
                    unsafe {
                        let own = lean_alloc_ctor(0, 0, 0);
                        lean_dec(io::lean_get_set_stdout(own));
                    }
                    FIRST.store(output(), Ordering::Relaxed);
                    slean_rt_core::alloc::add_heartbeats(1 << 40);
                });
                // the same thread, the same session: as `lean` has it
                on_the_worker(|| assert_eq!(output(), FIRST.load(Ordering::Relaxed)));
            });
            run(|| {
                on_the_worker(|| {
                    NEXT.store(output(), Ordering::Relaxed);
                    BEATS.store(
                        slean_rt_core::alloc::get_num_heartbeats(),
                        Ordering::Relaxed,
                    );
                });
            });
            assert_ne!(FIRST.load(Ordering::Relaxed), NEXT.load(Ordering::Relaxed));
            let beats = BEATS.load(Ordering::Relaxed);
            assert!(beats < 1 << 30, "{beats}");
        },
    );
}

/// spec 044 FR8: a run that has its process to itself, as a file of `verify-batch` has, gives it the priority that it asks for, as stock Lean's `lean` does: the
/// system's own, which others see. (It was told so, and the system wasn't.)
#[cfg(unix)]
#[test]
fn a_run_alone_in_its_process_gives_it_its_priority() {
    in_a_child("a_run_alone_in_its_process_gives_it_its_priority", || {
        let id = std::process::id();
        // SAFETY: asks the system for a number.
        let now = || unsafe { libc::getpriority(libc::PRIO_PROCESS, id as libc::id_t) };
        let asks = (now() + 3).min(19);
        session::Session::new()
            .run(|| {
                // SAFETY: two numbers; an owned `IO` result, released.
                unsafe {
                    let done = uv::system::lean_uv_os_setpriority(u64::from(id), i64::from(asks));
                    assert!(lean_io_result_is_ok(done));
                    lean_dec(done);
                }
            })
            .unwrap();
        assert_eq!(now(), asks);
    });
}

/// spec 044 FR8: a run that shares its process has a priority of its own, which the process has that stands for it (FR49). One that a module gave itself was the next modules' too, and on
/// macOS, where a priority is a whole process's, the build's. With 0 it's the calling thread's on Linux, which goes on with other runs' work, and elsewhere the process's. The process that
/// they share is the run's parent, whose priority it may ask for and change.
#[test]
fn a_run_that_shares_a_process_has_a_priority_of_its_own() {
    /// `osGetPriority`, and what the system says.
    fn of(id: u32) -> (i32, i32) {
        // SAFETY: an owned `IO` result that holds an `Int64`, read and released; and a question to the system.
        unsafe {
            let r = uv::system::lean_uv_os_getpriority(u64::from(id));
            assert!(lean_io_result_is_ok(r));
            let says = lean_unbox_uint64(lean_io_result_get_value(r)) as i32;
            lean_dec(r);
            (
                says,
                libc::getpriority(libc::PRIO_PROCESS, id as libc::id_t),
            )
        }
    }
    /// `osSetPriority`: whether it's done.
    fn set(id: u32, priority: i32) -> bool {
        // SAFETY: an owned `IO` result, released.
        unsafe {
            let r = uv::system::lean_uv_os_setpriority(u64::from(id), i64::from(priority));
            let is_done = lean_io_result_is_ok(r);
            lean_dec(r);
            is_done
        }
    }
    in_a_child(
        "a_run_that_shares_a_process_has_a_priority_of_its_own",
        || {
            const LINUX: bool = cfg!(target_os = "linux");
            let builds = || (of(0), of(std::process::id()));
            let before = builds();
            let (as_it_was, _) = of(0);
            let more = move |n: i32| (as_it_was + n).min(19);
            for _ in 0..2 {
                let r = run_apart(&sharing(false), move || {
                    let id = process_id();
                    assert_eq!((of(0).0, of(id).0), (as_it_was, as_it_was));
                    assert!(set(id, more(3)));
                    assert_eq!(of(id), (more(3), more(3)));
                    // out of range: refused, and nothing changes
                    assert!(!set(id, 40) && of(id).0 == more(3));
                    assert_eq!(of(0).0, if LINUX { as_it_was } else { more(3) });
                    assert!(set(0, more(5)));
                    assert_eq!(of(0).0, more(5));
                    assert_eq!(of(id).0, if LINUX { more(3) } else { more(5) });
                });
                r.unwrap().unwrap();
                assert_eq!(
                    builds(),
                    before,
                    "the process that they share keeps its own"
                );
            }
            // one that may leave asks for its own here, and leaves to change its process's
            let asks = run_apart(&sharing(true), || (of(0).0, session::may_leave()));
            assert_eq!(asks.unwrap(), Ok((as_it_was, true)));
            if !LINUX {
                let left = run_apart(&sharing(true), move || set(0, more(3)));
                assert_eq!((left.unwrap(), builds()), (Err(Ended::Left), before));
            }
            let parent = std::process::id();
            let r = run_apart(&sharing(true), move || (set(parent, more(7)), of(parent).0));
            assert_eq!(r.unwrap(), Ok((true, more(7))));
            assert_eq!(of(parent), (more(7), more(7)));
        },
    );
}

/// spec 044 FR49: a run that shares a process is its child, as Lake's process has started it in stock Lean's
/// build, and it is refused a signal to wait for, whose handler would be every run's.
#[test]
fn a_run_that_shares_a_process_is_its_child_and_waits_for_no_signal() {
    in_a_child(
        "a_run_that_shares_a_process_is_its_child_and_waits_for_no_signal",
        || {
            /// The `UInt64` of the `IO` result `r`.
            unsafe fn number(r: *mut lean_object) -> u64 {
                // SAFETY: an owned `IO` result, a boxed `UInt64`'s, which is released.
                unsafe {
                    assert!(lean_io_result_is_ok(r));
                    let n = lean_unbox_uint64(lean_io_result_get_value(r));
                    lean_dec(r);
                    n
                }
            }
            let r = run_apart(&sharing(false), move || {
                // SAFETY: owned results, read and released; the signal is owned.
                unsafe {
                    let parent = number(uv::system::lean_uv_os_getppid());
                    assert_eq!(parent, u64::from(std::process::id()));
                    let id = number(uv::system::lean_uv_os_getpid());
                    assert_eq!(id, u64::from(process_id()));

                    let signal = uv::signal::lean_uv_signal_mk(libc::SIGUSR1 as u32, 0);
                    assert!(lean_io_result_is_ok(signal));
                    let waits = uv::signal::lean_uv_signal_next(lean_io_result_get_value(signal));
                    assert!(!lean_io_result_is_ok(waits));
                    lean_dec(waits);
                    lean_dec(signal);
                }
            });
            r.unwrap().unwrap();
        },
    );
}

/// What's to run when a timer fires was attached to it, all of it, or not yet, or too late.
const ATTACHES: u8 = 0;
const IS_THERE: u8 = 1;
const TOO_LATE: u8 = 2;

thread_local! {
    /// The calling thread attaches something now ([`timer`]).
    static HERE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// A closure that runs `f`, for a timer to which others are attached besides: once all are there. It does nothing where the timer was faster than that.
fn closure_of(f: fn(), state: &'static AtomicU8) -> *mut lean_object {
    unsafe extern "C-unwind" fn run(
        f: *mut lean_object,
        state: *mut lean_object,
        _: *mut lean_object,
    ) -> *mut lean_object {
        // SAFETY: the addresses of a `fn()` and of a static, boxed below.
        let (f, state): (fn(), &AtomicU8) =
            unsafe { std::mem::transmute((lean_unbox(f), lean_unbox(state))) };
        if HERE.get() {
            state.store(TOO_LATE, Ordering::Release);
        }
        while state.load(Ordering::Acquire) == ATTACHES {
            std::thread::yield_now();
        }
        if state.load(Ordering::Acquire) == IS_THERE {
            f();
        }
        lean_box(0)
    }
    // SAFETY: a closure with its first two arguments, scalars.
    unsafe {
        let c = lean_alloc_closure(run as *mut std::ffi::c_void, 3, 2);
        lean_closure_set(c, 0, lean_box(f as usize));
        lean_closure_set(c, 1, lean_box(std::ptr::from_ref(state).addr()));
        c
    }
}

/// A timer that fires in `ms` milliseconds: the task that ends then, with `then` to run at once there. Where it has fired before all of these are attached, as on a machine with much to do, the
/// thread that attaches one would do it itself, for ever if it has no end: then none does anything, and there's another one, which takes twice as long.
fn timer(ms: u64, then: &[fn()]) -> *mut lean_object {
    let state: &'static AtomicU8 = Box::leak(Box::new(AtomicU8::new(ATTACHES)));
    // SAFETY: owned results; the promise and its timer are released, held by the loop until
    // it fires; the tasks of `then` are kept alive by the manager.
    unsafe {
        let value = |r: *mut lean_object| {
            assert!(lean_io_result_is_ok(r));
            let v = lean_io_result_get_value(r);
            lean_inc(v);
            lean_dec(r);
            v
        };
        let t = value(uv::timer::lean_uv_timer_mk(ms, 0));
        let p = value(uv::timer::lean_uv_timer_next(t));
        lean_dec(t);
        let fired = slean_rt_core::task::lean_io_promise_result_opt(p);
        lean_dec(p);
        HERE.set(true);
        for f in then {
            lean_inc(fired);
            let next = slean_rt_core::task::lean_io_map_task;
            lean_dec(next(closure_of(*f, state), fired, lean_box(0), 1));
        }
        HERE.set(false);
        let is = state.compare_exchange(ATTACHES, IS_THERE, Ordering::AcqRel, Ordering::Acquire);
        if is.is_ok() {
            return fired;
        }
        lean_dec(fired);
    }
    timer(2 * ms, then)
}

/// spec 044 FR44: what a session's code does when a timer fires is done on no thread the others need: a
/// continuation (`sync := true`) that never ends keeps no other session's timer from firing, nor does one
/// of the process's own code (a lakefile's). Those of one session run one after the other, in the order
/// the loop's thread has them (of one timer's, the last added first).
#[test]
fn a_continuation_keeps_no_other_session_from_the_event_loop() {
    in_a_child(
        "a_continuation_keeps_no_other_session_from_the_event_loop",
        || {
            static STARTED: AtomicUsize = AtomicUsize::new(0);
            static ENDS: AtomicBool = AtomicBool::new(false);
            static ORDER: Mutex<Vec<u32>> = Mutex::new(Vec::new());
            fn fires(then: &[fn()]) {
                // SAFETY: the owned task's value is read once it is there, and the task released.
                unsafe {
                    let t = timer(5, then);
                    slean_rt_core::task::lean_task_get(t);
                    lean_dec(t);
                }
            }
            let endless = || {
                STARTED.fetch_add(1, Ordering::Relaxed);
                while !ENDS.load(Ordering::Relaxed) {
                    std::thread::sleep(Duration::from_millis(1));
                }
            };
            fires(&[endless]);
            assert!(wait(|| STARTED.load(Ordering::Relaxed) == 1));
            let r = run_apart(&sharing(false), move || {
                fires(&[endless]);
                assert!(wait(|| STARTED.load(Ordering::Relaxed) == 2));
            });
            r.unwrap().unwrap();
            let fired = std::thread::spawn(|| {
                let note = |n: u32| ORDER.lock().unwrap().push(n);
                run_apart(&sharing(false), move || {
                    fires(&[
                        || {
                            std::thread::sleep(Duration::from_millis(30));
                            ORDER.lock().unwrap().push(2);
                        },
                        || ORDER.lock().unwrap().push(1),
                    ]);
                    assert!(wait(|| ORDER.lock().unwrap().len() == 2));
                    note(3);
                })
            });
            assert!(
                wait(|| fired.is_finished()),
                "the other session's timer fires"
            );
            fired.join().unwrap().unwrap().unwrap();
            assert_eq!(*ORDER.lock().unwrap(), [1, 2, 3]);
            ENDS.store(true, Ordering::Relaxed);
        },
    );
}

/// spec 010 FR104: a thread that runs tasks has a name that says which kind it is of, and the system has it, too.
#[test]
fn a_thread_that_runs_tasks_says_which_kind_it_is() {
    in_a_child("a_thread_that_runs_tasks_says_which_kind_it_is", || {
        static NAMES: Mutex<Vec<String>> = Mutex::new(Vec::new());
        fn note() {
            let thread = std::thread::current();
            #[cfg(target_os = "linux")]
            {
                let told = std::fs::read_to_string("/proc/thread-self/comm").unwrap();
                assert_eq!(told.trim(), thread.name().unwrap_or_default());
            }
            let mut names = NAMES.lock().unwrap();
            names.push(thread.name().unwrap_or("none").to_string());
        }
        let said = |n: usize| {
            assert!(wait(|| NAMES.lock().unwrap().len() == n));
            NAMES.lock().unwrap()[n - 1].clone()
        };
        // SAFETY: the owned tasks move into the calls, and are kept alive by the manager until they ran.
        let spawn = |body: fn(), prio: u32| unsafe {
            lean_dec(slean_rt_core::task::lean_task_spawn_core(
                closure(body),
                prio,
                true,
            ))
        };
        spawn(note, 0);
        assert_eq!(said(1), "lean-worker");
        // (one above the highest priority of the queue has a thread of its own)
        spawn(note, 9);
        assert_eq!(said(2), "lean-dedicated");
        // SAFETY: the owned task, released.
        unsafe { lean_dec(timer(5, &[note])) };
        assert_eq!(said(3), "lean-uv-beside");
        // A task that's queued as its session ends: the only worker has another one until then.
        static ENDED: AtomicBool = AtomicBool::new(false);
        run_apart(&sharing(false), move || {
            let sleeps = || {
                while !ENDED.load(Ordering::Relaxed) {
                    std::thread::sleep(Duration::from_millis(1));
                }
            };
            spawn(sleeps, 0);
            spawn(note, 0);
        })
        .unwrap()
        .unwrap();
        ENDED.store(true, Ordering::Relaxed);
        assert_eq!(said(4), "lean-left-over");
    });
}

/// spec 044 FR44: `Loop.alive` is about the session's own timers and sockets, as in a process of its own: a
/// timer of another session doesn't count.
#[test]
fn the_loop_is_alive_for_the_session_that_has_work_in_it() {
    in_a_child(
        "the_loop_is_alive_for_the_session_that_has_work_in_it",
        || {
            static STARTED: AtomicBool = AtomicBool::new(false);
            static ENDS: AtomicBool = AtomicBool::new(false);
            // SAFETY: no argument.
            let alive = || unsafe { uv::event_loop::lean_uv_event_loop_alive() } != 0;
            let long = std::thread::spawn(move || {
                run_apart(&sharing(false), move || {
                    assert!(!alive());
                    // SAFETY: the owned task of a timer that never fires here.
                    unsafe { lean_dec(timer(3_600_000, &[])) };
                    STARTED.store(true, Ordering::Relaxed);
                    while !ENDS.load(Ordering::Relaxed) {
                        assert!(alive());
                        std::thread::sleep(Duration::from_millis(1));
                    }
                })
            });
            assert!(wait(|| STARTED.load(Ordering::Relaxed)));
            let short = run_apart(&sharing(false), move || {
                assert!(!alive(), "the other session's timer");
                let fired = timer(20, &[]);
                assert!(alive());
                // SAFETY: the owned task's value is read once it is there, and the task released.
                unsafe {
                    slean_rt_core::task::lean_task_get(fired);
                    lean_dec(fired);
                }
                assert!(wait(|| !alive()), "it fired");
            });
            short.unwrap().unwrap();
            ENDS.store(true, Ordering::Relaxed);
            long.join().unwrap().unwrap().unwrap();
        },
    );
}

/// spec 044 FR6: a `Std.Condvar` made before any session was is each session's own, as the lock that goes with it
/// is: another session's notifications wake nobody here, this one's do.
#[test]
fn a_global_condvar_is_each_session_s_own() {
    use slean_rt_core::mutex::*;
    in_a_child("a_global_condvar_is_each_session_s_own", || {
        let on = |f: unsafe extern "C-unwind" fn(*mut lean_object) -> *mut lean_object,
                  o: usize| {
            // SAFETY: a lock or a condition variable, never freed.
            unsafe { f(o as *mut lean_object) };
        };
        let (condvar, lock) = session::run_pristine_tracking(|| {
            // SAFETY: new objects.
            unsafe {
                (
                    lean_io_condvar_new() as usize,
                    lean_io_basemutex_new() as usize,
                )
            }
        });
        static WAITS: AtomicBool = AtomicBool::new(false);
        static NOTIFIED_ELSEWHERE: AtomicBool = AtomicBool::new(false);
        static WOKEN: AtomicBool = AtomicBool::new(false);
        let until = |what: &AtomicBool| {
            while !what.load(Ordering::SeqCst) {
                std::thread::sleep(Duration::from_millis(1));
            }
        };
        let waits = std::thread::spawn(move || {
            run_apart(&sharing(false), move || {
                let waiter = std::thread::spawn(session::carry(move || {
                    on(lean_io_basemutex_lock, lock);
                    WAITS.store(true, Ordering::SeqCst);
                    // SAFETY: as above; the lock is held.
                    let (c, m) = (condvar as *mut lean_object, lock as *mut lean_object);
                    unsafe { lean_io_condvar_wait(c, m) };
                    WOKEN.store(true, Ordering::SeqCst);
                    on(lean_io_basemutex_unlock, lock);
                }));
                until(&WAITS);
                // (free once it waits)
                on(lean_io_basemutex_lock, lock);
                on(lean_io_basemutex_unlock, lock);
                until(&NOTIFIED_ELSEWHERE);
                std::thread::sleep(Duration::from_millis(100));
                assert!(!WOKEN.load(Ordering::SeqCst), "by another session");
                on(lean_io_condvar_notify_one, condvar);
                waiter.join().unwrap();
            })
        });
        until(&WAITS);
        let other = run_apart(&sharing(false), move || {
            on(lean_io_basemutex_lock, lock);
            on(lean_io_condvar_notify_all, condvar);
            on(lean_io_basemutex_unlock, lock);
        });
        other.unwrap().unwrap();
        NOTIFIED_ELSEWHERE.store(true, Ordering::SeqCst);
        waits.join().unwrap().unwrap().unwrap();
        assert!(WOKEN.load(Ordering::SeqCst));
    });
}

/// spec 012 FR5: a file has nobody to share with however many files its build had before it: they're over. As soon as two run beside each other both have
/// company, and so has every file after them. What isn't a build's file has none. (grh-lean, Dec 28, 2026: one module behind an edit took 5.5 s for 4.0.)
#[test]
fn who_runs_beside_nobody_has_nobody_to_share_with() {
    in_a_child("who_runs_beside_nobody_has_nobody_to_share_with", || {
        let has = |s: &Arc<Session>| s.run(session::has_company).ok().expect("it ran");
        let of_lake = Session::new();
        let mut over = Vec::new();
        for _ in 0..3 {
            let alone = sharing(true);
            // (it asks once for each thing that it could share)
            assert!(!has(&alone) && !has(&alone) && !has(&of_lake));
            // (who is over may be there still, until another thread has freed it)
            alone.end();
            over.push(alone);
        }
        let [one, beside] = [(); 2].map(|()| sharing(true));
        assert!(!has(&one) && has(&beside) && has(&one));
        assert!(!has(&of_lake) && !session::has_company());
        one.end();
        beside.end();
        assert!(has(&sharing(true)), "the build is one whose files do");
    });
}
