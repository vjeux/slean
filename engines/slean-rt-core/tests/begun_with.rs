//! What the sessions of a process begin with, where that was made before them (spec 044 FR60, FR61, FR62; `slean check`, spec 033 FR2).
//! Each test is a child process, whose sessions are its own.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::frame::Owned;
use slean_rt_core::io;
use slean_rt_core::lean::*;
use slean_rt_core::runs;
use slean_rt_core::session::{self, Ended, Session};
use slean_rt_core::stop::run_apart;
use slean_rt_core::task::{lean_io_promise_new, lean_task_spawn_core};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::time::{Duration, Instant};

/// Runs `test` of this binary as a child, where `made` runs before the sessions begin and `then` after that.
fn in_a_child<T>(test: &str, made: impl FnOnce() -> T, then: impl FnOnce(T)) {
    if std::env::var_os("SLEAN_BEGUN_CASE").is_some() {
        // SAFETY: once, before any Lean code runs in this process.
        unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
        session::enable();
        slean_rt_core::task::lean_init_task_manager_using(2);
        let made = made();
        session::freeze();
        then(made);
        println!("all well");
        slean_rt_core::ending::process_exit(0);
    }
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env("SLEAN_BEGUN_CASE", "1")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    let erred = String::from_utf8_lossy(&out.stderr);
    let is_well = said.contains("all well") && out.status.success();
    assert!(is_well, "{said}{erred}\n{}", out.status);
}

/// Waits until `done`, for 20 seconds at most: whether it was.
fn wait(done: impl Fn() -> bool) -> bool {
    let until = Instant::now() + Duration::from_secs(20);
    while !done() && Instant::now() < until {
        std::thread::sleep(Duration::from_millis(1));
    }
    done()
}

/// How often [`value`] ran.
static RUNS: AtomicUsize = AtomicUsize::new(0);

/// A thunk's function: a new pair of the number of the session that it runs in, and what it was given.
unsafe extern "C-unwind" fn value(given: lean_obj_arg, _: lean_obj_arg) -> lean_obj_res {
    RUNS.fetch_add(1, SeqCst);
    // SAFETY: a new object, which takes the reference to `given`.
    unsafe {
        let pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_box(session::bound_session_id() as usize));
        lean_ctor_set(pair, 1, given);
        pair
    }
}

/// A thunk that nobody has asked, whose function was given `given`.
fn thunk(given: *mut lean_object) -> *mut lean_object {
    // SAFETY: a closure of arity 2 with one owned argument, which the thunk takes.
    unsafe {
        let c = lean_alloc_closure(value as *mut c_void, 2, 1);
        lean_closure_set(c, 0, given);
        lean_mk_thunk(c)
    }
}

/// The value of the thunk at `t`, by its address, and what's first in it.
fn ask(t: usize) -> (usize, usize) {
    // SAFETY: a thunk that lives as long as the process, or its session's, whose value is a pair.
    unsafe {
        let v = lean_thunk_get(t as *mut lean_object);
        (v as usize, lean_unbox(lean_ctor_get(v, 0)))
    }
}

/// Whether the thunk at `t` has a value of its own.
fn has_value(t: usize) -> bool {
    // SAFETY: as [`ask`]'s.
    let t = unsafe { &*lean_to_thunk(t as *mut lean_object) };
    !t.m_value.load(SeqCst).is_null()
}

/// spec 044 FR60: a thunk that nobody had asked by the time the sessions begin is each session's own: its function runs once in each, whichever of the session's threads
/// ask, and what it gives goes with the session. The thunk itself gets no value. One that had been asked is the same for all.
#[test]
fn each_session_has_a_value_of_its_own() {
    let made = || {
        let asked = thunk(lean_box(7)) as usize;
        assert_eq!((ask(asked).1, RUNS.swap(0, SeqCst)), (0, 1));
        (thunk(lean_box(7)) as usize, asked)
    };
    in_a_child("each_session_has_a_value_of_its_own", made, |(t, asked)| {
        const THREADS: usize = 4;
        const SESSIONS: usize = 50;
        let sessions: Vec<Arc<Session>> = (0..SESSIONS).map(|_| Session::new()).collect();
        let mut values = std::collections::BTreeSet::new();
        for s in &sessions {
            let ask_all = || {
                // SAFETY: the thunk's function, a reference of its own.
                unsafe {
                    let c = slean_rt_core::object::thunk_closure(t as *mut lean_object);
                    assert!(!c.is_null());
                    lean_dec(c);
                }
                let start = std::sync::Barrier::new(THREADS);
                std::thread::scope(|scope| {
                    let asks: Vec<_> = (0..THREADS)
                        .map(|_| {
                            let (s, start) = (s.clone(), &start);
                            scope.spawn(move || {
                                let _bound = session::bind(s);
                                start.wait();
                                (ask(t), ask(asked))
                            })
                        })
                        .collect();
                    let all: Vec<_> = asks.into_iter().map(|a| a.join().unwrap()).collect();
                    assert!(all.iter().all(|a| *a == all[0]), "{all:?}");
                    // SAFETY: as above: it has a value for this session now, and so runs no more.
                    let c = unsafe { slean_rt_core::object::thunk_closure(t as *mut lean_object) };
                    assert!(c.is_null());
                    all[0]
                })
            };
            let (own, everyones) = s.run(ask_all).unwrap();
            assert_eq!((own.1, everyones.1), (s.id() as usize, 0));
            assert!(values.insert(own.0), "a value of its own");
        }
        assert_eq!(RUNS.load(SeqCst), SESSIONS);
        assert!(!has_value(t) && has_value(asked));
    });
}

/// spec 044 FR60: what a session's thunk holds is freed with the session, and what the thunk's function was given isn't.
#[test]
fn a_session_s_value_goes_with_it() {
    fn refs(o: usize) -> i32 {
        // SAFETY: a live object.
        unsafe { lean_internal_get_rc(o as *mut lean_object) }
    }
    /// A thunk's function: a pair of the object that [`GIVEN`] names.
    unsafe extern "C-unwind" fn holds(_: lean_obj_arg) -> lean_obj_res {
        let given = GIVEN.load(SeqCst) as *mut lean_object;
        // SAFETY: a new object with a new reference to one that lives.
        unsafe {
            lean_inc(given);
            let some = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(some, 0, given);
            some
        }
    }
    static GIVEN: AtomicUsize = AtomicUsize::new(0);
    // SAFETY: a closure of arity 1, which the thunk takes.
    let made = || unsafe { lean_mk_thunk(lean_alloc_closure(holds as *mut c_void, 1, 0)) as usize };
    in_a_child("a_session_s_value_goes_with_it", made, |t| {
        // SAFETY: a new object, which threads share, and this test has.
        let o = unsafe {
            let o = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(o, 0, lean_box(1));
            slean_rt_core::object::lean_mark_mt(o);
            o as usize
        };
        GIVEN.store(o, SeqCst);
        for _ in 0..20 {
            let asks = move || {
                // SAFETY: the thunk lives as long as the process.
                unsafe { lean_thunk_get(t as *mut lean_object) };
                refs(o)
            };
            assert_eq!(run_apart(&Session::new(), asks).unwrap(), Ok(-2));
            assert!(wait(|| refs(o) == -1), "{} references", -refs(o));
        }
    });
}

/// spec 044 FR61: what's made before the sessions begin is all right for them but for a task, a promise, or an object of the runtime's of which nobody has said that it's
/// everybody's: that's said, once.
#[test]
fn what_sessions_cannot_share_is_said() {
    unsafe extern "C-unwind" fn nothing(_: *mut c_void) {}
    unsafe extern "C-unwind" fn no_children(_: *mut c_void, _: b_lean_obj_arg) {}
    unsafe extern "C-unwind" fn seven(_: lean_obj_arg) -> lean_obj_res {
        lean_box(7)
    }
    let made = || {
        let class = || lean_register_external_class(Some(nothing), Some(no_children));
        let (known, unknown) = (class(), class());
        session::is_everyones(known);
        // SAFETY: new objects, whose references stay with this process.
        unsafe {
            let all = [
                session::made_for_all(|| {
                    lean_st_mk_ref(thunk(lean_box(0)));
                    lean_mk_string(c"a text".as_ptr());
                    lean_alloc_external(known, core::ptr::null_mut());
                }),
                session::made_for_all(|| {
                    let c = lean_alloc_closure(seven as *mut c_void, 1, 0);
                    slean_rt_core::task::lean_task_get(lean_task_spawn_core(c, 0, false));
                }),
                session::made_for_all(|| drop(Owned::from_raw(lean_io_promise_new()))),
                session::made_for_all(|| {
                    lean_alloc_external(unknown, core::ptr::null_mut());
                }),
                session::made_for_all(|| ()),
            ];
            all.map(|(_, left)| left)
        }
    };
    in_a_child("what_sessions_cannot_share_is_said", made, |left| {
        let is = [
            None,
            Some("a task"),
            Some("a promise"),
            Some("an object of the runtime's"),
            None,
        ];
        assert_eq!(left, is);
    });
}

/// spec 044 FR61: whoever made something for all sessions is told of a task or a promise that it left, also where that never ends and the function of a thunk holds it, which
/// stays for good: nobody waits for one before that. (Red first: the end of what comes before the sessions waited for the promise.)
#[test]
fn what_never_ends_holds_up_no_beginning() {
    unsafe extern "C-unwind" fn never(_: lean_obj_arg) -> lean_obj_res {
        loop {
            std::thread::sleep(Duration::from_secs(1));
        }
    }
    let made = || {
        // SAFETY: new objects, which the thunks take: one of each that threads share already, and one that they don't.
        unsafe {
            let shared = |t: *mut lean_object| {
                slean_rt_core::object::lean_mark_mt(t);
                t
            };
            let task = || lean_task_spawn_core(lean_alloc_closure(never as *mut _, 1, 0), 0, false);
            let all = [
                session::made_for_all(|| thunk(lean_io_promise_new())),
                session::made_for_all(|| shared(thunk(lean_io_promise_new()))),
                session::made_for_all(|| thunk(task())),
                session::made_for_all(|| shared(thunk(task()))),
            ];
            all.map(|(t, left)| (t as usize, left.unwrap()))
        }
    };
    in_a_child("what_never_ends_holds_up_no_beginning", made, |all| {
        let left = all.map(|(_, left)| left);
        assert_eq!(left, ["a promise", "a promise", "a task", "a task"]);
        for (t, _) in all {
            // SAFETY: a thunk that lives as long as the process, and its function a reference of its own.
            unsafe {
                assert!(slean_rt_core::object::is_kept(t as *mut lean_object));
                let f = slean_rt_core::object::thunk_closure(t as *mut lean_object);
                assert!(slean_rt_core::object::is_kept(f));
            }
        }
    });
}

/// `IO.FS.createDir path`: whether it did.
fn create_dir(path: &Path) -> bool {
    let path = Owned::string(path.as_os_str().as_encoded_bytes()).into_raw();
    // SAFETY: a string this owns, lent and released; the result is owned.
    unsafe {
        let r = Owned::from_raw(io::lean_io_create_dir(path));
        lean_dec(path);
        r.borrow().ctor_tag() == Some(0)
    }
}

/// How many files there are in the directory for temporary ones.
fn temporary() -> usize {
    std::fs::read_dir(std::env::temp_dir()).unwrap().count()
}

/// spec 044 FR62: a session that has only its imports' code here leaves before it changes anything outside, and before code of its file's own runs, so that nothing's done twice
/// when it starts over. One that may leave, but isn't such a session, changes what it wants and goes on. To ask whether a result may be written is no change.
#[test]
fn a_run_with_its_imports_code_alone_leaves_before_it_changes_anything() {
    let test = "a_run_with_its_imports_code_alone_leaves_before_it_changes_anything";
    in_a_child(
        test,
        || (),
        |()| {
            // (a directory of its own for temporary files, which nobody else writes into)
            let dir: PathBuf =
                std::env::temp_dir().join(format!("slean-begun-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            // SAFETY: this process has no other thread that reads the environment now.
            for v in ["TMPDIR", "TMP", "TEMP"] {
                unsafe { std::env::set_var(v, &dir) };
            }
            assert_eq!(temporary(), 0);
            let only_imports = || {
                let s = Session::new();
                s.only_imports_run();
                s
            };
            let made = dir.join("made");
            type Does = fn(&Path) -> bool;
            let does: [(&str, Does); 5] = [
                ("a directory", create_dir),
                // SAFETY: the results are owned.
                ("a temporary file", |_| unsafe {
                    Owned::from_raw(io::lean_io_create_tempfile())
                        .borrow()
                        .ctor_tag()
                        == Some(0)
                }),
                // SAFETY: as above.
                ("a temporary directory", |_| unsafe {
                    Owned::from_raw(io::lean_io_create_tempdir())
                        .borrow()
                        .ctor_tag()
                        == Some(0)
                }),
                ("code of its own", |_| {
                    !session::leaves_before("code of its own")
                }),
                // SAFETY: as above.
                ("a file opened to read and write", |at| unsafe {
                    std::fs::write(at, "there").unwrap();
                    let path = Owned::string(at.as_os_str().as_encoded_bytes()).into_raw();
                    let r = Owned::from_raw(io::lean_io_prim_handle_mk(path, 3));
                    lean_dec(path);
                    let is_open = r.borrow().ctor_tag() == Some(0);
                    // (Windows lets nobody remove it as long as it's open)
                    drop(r);
                    std::fs::remove_file(at).unwrap();
                    is_open
                }),
            ];
            for (what, does) in does {
                let at = made.clone();
                // (what it did: 1 where it did nothing, 2 where it did)
                static DID: AtomicUsize = AtomicUsize::new(0);
                DID.store(0, SeqCst);
                let r = run_apart(&only_imports(), move || {
                    assert!(session::writes_result(), "it goes on");
                    DID.store(1 + usize::from(does(&at)), SeqCst);
                });
                assert_eq!(r.unwrap(), Err(Ended::Left), "{what}");
                assert!(wait(|| DID.load(SeqCst) != 0), "{what}");
                assert_eq!(DID.load(SeqCst), 1, "{what}");
                assert_eq!(temporary(), 0, "{what}");
                // (the same in a run that may leave, and doesn't for this)
                let (at, s) = (made.clone(), Session::new());
                s.shares_process(true);
                assert_eq!(
                    run_apart(&s, move || does(&at)).unwrap(),
                    Ok(true),
                    "{what}"
                );
                std::fs::remove_dir_all(&dir).unwrap();
                std::fs::create_dir_all(&dir).unwrap();
            }
            // what changes nothing it does here
            let r = run_apart(&only_imports(), || {
                (session::writes_result(), session::may_leave())
            });
            assert_eq!(r.unwrap(), Ok((true, true)));
            // nor does what it prints, where whoever runs it has given it a stream for that; the process's own output is everybody's
            for (own, is) in [(true, Ok(true)), (false, Err(Ended::Left))] {
                let (s, at) = (only_imports(), dir.join("printed"));
                if own {
                    s.capture(1, std::fs::File::create(&at).unwrap()).unwrap();
                }
                let r = run_apart(&s, || {
                    // SAFETY: the results are owned.
                    unsafe {
                        let out = Owned::from_raw(io::lean_get_stdout());
                        let put = out.borrow().field(4).to_owned();
                        let said = Owned::string(b"said").into_raw();
                        let r = lean_apply_2(put.into_raw(), said, lean_box(0));
                        Owned::from_raw(r).borrow().ctor_tag() == Some(0)
                    }
                });
                assert_eq!(r.unwrap(), is, "its own: {own}");
                if own {
                    s.flush_streams();
                    assert_eq!(std::fs::read_to_string(&at).unwrap(), "said");
                }
            }
            std::fs::remove_dir_all(&dir).unwrap();
        },
    );
}

/// spec 033 FR7: a thread that does nothing of a run's work can tell it to leave: one whose time is up. Whoever waits for the run goes on, also when its code never ends. If the run is over at
/// that very moment, it has its result or has left, and nothing of it is touched that's freed.
#[test]
fn a_run_can_be_told_to_leave() {
    in_a_child(
        "a_run_can_be_told_to_leave",
        || (),
        |()| {
            static ENDS: AtomicBool = AtomicBool::new(false);
            let told = |s: &Arc<Session>| s.is_told_to_leave("no time left");
            let s = Session::new();
            s.only_imports_run();
            let clock = {
                let s = s.clone();
                std::thread::spawn(move || {
                    std::thread::sleep(Duration::from_millis(50));
                    told(&s) && told(&s)
                })
            };
            let r = run_apart(&s, || {
                while !ENDS.load(SeqCst) {
                    std::thread::sleep(Duration::from_millis(1));
                }
            });
            assert_eq!(r.unwrap(), Err(Ended::Left));
            assert_eq!(s.left_for(), "no time left");
            clock.join().unwrap();
            ENDS.store(true, SeqCst);
            drop(s);
            // one that writes its own result can't be told any more: whoever waits for its end finds that whole. It leaves by itself all the same, before code of its own runs, say
            static WAS_TOLD: AtomicUsize = AtomicUsize::new(0);
            let s = Session::new();
            s.only_imports_run();
            let (its, file) = (s.clone(), std::env::temp_dir().join("M.olean"));
            let r = run_apart(&s, move || {
                runs::writes_outputs_of(&["-o".into(), file.to_str().unwrap().into()]);
                assert!(runs::asks_to_write_its_result(&file).is_ok());
                WAS_TOLD.store(1 + usize::from(told(&its)), SeqCst);
                assert!(!session::over() && session::writes_result());
                assert!(session::leaves_before("code of its own"));
                assert!(runs::asks_to_write_its_result(&file).is_err());
            });
            assert_eq!(r.unwrap(), Err(Ended::Left));
            assert_eq!(WAS_TOLD.load(SeqCst), 1);
            assert_eq!(s.left_for(), "code of its own");
            drop(s);
            // one that's over has nothing to leave
            let s = Session::new();
            s.only_imports_run();
            assert_eq!(run_apart(&s, || 7).unwrap(), Ok(7));
            assert!(!told(&s));
            drop(s);
            // and at that very moment
            let gone = Arc::new(AtomicUsize::new(0));
            let (mut over, mut left) = (0, 0);
            for i in 0..3000u64 {
                let s = Session::new();
                s.only_imports_run();
                #[cfg(unix)]
                s.capture(1, std::fs::File::create("/dev/null").unwrap())
                    .unwrap();
                let clock = {
                    let (s, gone) = (s.clone(), gone.clone());
                    std::thread::spawn(move || {
                        for _ in 0..i % 300 {
                            std::hint::spin_loop();
                        }
                        s.is_told_to_leave("no time left");
                        drop(s);
                        gone.fetch_add(1, SeqCst);
                    })
                };
                let r = run_apart(&s, move || {
                    for _ in 0..(i * 7) % 300 {
                        std::hint::spin_loop();
                    }
                    i
                });
                match r.unwrap() {
                    Ok(n) if n == i => over += 1,
                    Err(Ended::Left) => left += 1,
                    other => panic!("{other:?}"),
                }
                drop(s);
                clock.join().unwrap();
            }
            assert_eq!((over + left, gone.load(SeqCst)), (3000, 3000));
            let is_all_gone = || matches!(session::census(), (made, freed, 0) if made == freed);
            assert!(
                wait(is_all_gone),
                "sessions, those freed, and tasks: {:?}",
                session::census()
            );
            println!("{over} were over, {left} left");
        },
    );
}
