//! A build whose process a module's run broke goes on in a new one, or ends and says whose run it was; what a run
//! changes outside is noted (spec 044 FR40, FR41, FR51). Each case is a child process, a small build.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::frame::Owned;
use slean_rt_core::io::{
    lean_io_create_tempdir, lean_io_create_tempfile, lean_io_prim_handle_mk, lean_io_remove_dir,
    lean_io_remove_file,
};
use slean_rt_core::lean::{self, lean_object};
use slean_rt_core::runs;
use slean_rt_core::session::Session;
use slean_rt_core::stop::run_apart;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// Runs this binary's test `test` as a child on `case`, with the variable a build starts it with, if
/// it does: what it printed, then how it ended.
fn child(test: &str, case: &str, variable: Option<(&str, String)>) -> String {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env("SLEAN_RUNS_CASE", case)
        .envs(variable)
        .output()
        .unwrap();
    format!(
        "{}{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        out.status
    )
}

fn case() -> Option<String> {
    std::env::var("SLEAN_RUNS_CASE").ok()
}

fn start() {
    slean_base::panic::install_hook();
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    slean_rt_core::session::enable();
    slean_rt_core::session::freeze();
    slean_rt_core::task::lean_init_task_manager_using(2);
}

/// `f` applied to the path `path`, a Lean string: its `IO` result, which holds a value.
fn on(path: &[u8], f: impl FnOnce(*mut lean_object) -> *mut lean_object) -> Owned {
    let path = Owned::string(path).into_raw();
    // SAFETY: a string this owns, lent to `f` and released; `f`'s result is owned.
    let r = unsafe {
        let r = Owned::from_raw(f(path));
        lean::lean_dec(path);
        r
    };
    assert_eq!(r.borrow().ctor_tag(), Some(0));
    r
}

/// Opens `path` for writing, as `IO.FS.Handle.mk path .write` does.
fn write_to(path: &Path) {
    // SAFETY: a borrowed string and a mode.
    on(path.to_str().unwrap().as_bytes(), |p| unsafe {
        lean_io_prim_handle_mk(p, 1)
    });
}

/// A run named `name` of the build: `f` as a session, on a thread of its own.
fn module(name: &'static str, f: impl FnOnce() + Send + 'static) -> std::thread::JoinHandle<()> {
    module_with(name, None, f)
}

/// The same, of a module whose note of a process of its own is `note`.
fn module_with(
    name: &'static str,
    note: Option<PathBuf>,
    f: impl FnOnce() + Send + 'static,
) -> std::thread::JoinHandle<()> {
    std::thread::spawn(move || {
        let run = runs::run(name, note.as_deref()).unwrap();
        let s = Session::new();
        run.notes(&s);
        let _ = run_apart(&s, f).unwrap();
        println!("{name} ended");
    })
}

/// What a wild write does.
fn segfault() {
    // SAFETY: none: the fault is what the test is for.
    unsafe { std::ptr::null_mut::<u64>().add(64).write_volatile(1) }
}

fn wait() {
    std::thread::sleep(Duration::from_secs(600))
}

/// The C library's `snprintf` at every level: the stack ends in that library's code.
#[inline(never)]
fn deep_in_c(n: u64) -> i32 {
    let mut buf = [0u8; 64];
    // SAFETY: writes at most 64 bytes, a NUL among them.
    let k = unsafe { libc::snprintf(buf.as_mut_ptr().cast(), 64, c"%.17g".as_ptr(), n as f64) };
    if n == u64::MAX {
        return k;
    }
    deep_in_c(n + 1) + i32::from(std::hint::black_box(&buf)[0])
}

/// spec 044 FR40: a run that raises a fatal signal, one the C library aborts, a machine out of memory and a
/// wait for what a stopped session holds each end the build, where a target is half done, once what ends the processes
/// of its other modules ran: with status 1, and saying whose run it was, where one was. So does a second
/// failure meanwhile, and one in what comes before the end. A process none of whose runs is going
/// on ends as any.
#[test]
fn a_run_that_breaks_the_process_ends_the_build_by_name() {
    let test = "a_run_that_breaks_the_process_ends_the_build_by_name";
    let Some(how) = case() else {
        for (how, signal, of) in [
            ("signal", "11", "error: a: "),
            ("c-abort", "6", "error: a: "),
            ("deep-in-c", "6", "error: a: "),
            ("machine", "6", "error: "),
            ("held", "6", "error: "),
            ("exit", "6", "error: a: "),
            ("two-at-once", "", "error: a: "),
            ("before-breaks", "11", "error: a: "),
        ] {
            let start = Instant::now();
            let out = child(test, how, None);
            assert!(out.contains("d ended") && !out.contains("b ended"), "{out}");
            let why = format!("{of}a module's run ended this build (signal {signal}");
            assert!(out.contains(&why), "{how}: {out}");
            assert!(out.contains("a target that isn't done had"), "{how}: {out}");
            assert!(out.ends_with("exit status: 1"), "{how}: {out}");
            assert_eq!(
                out.contains("processes ended"),
                how != "before-breaks",
                "{how}: {out}"
            );
            assert!(start.elapsed() < Duration::from_secs(50), "{how}");
        }
        let out = child(test, "idle", None);
        assert!(
            out.contains("\nsignal: 11") && !out.contains("ended this build"),
            "{out}"
        );
        return;
    };
    start();
    static BEFORE_BREAKS: AtomicBool = AtomicBool::new(false);
    BEFORE_BREAKS.store(how == "before-breaks", Ordering::Relaxed);
    runs::set_up(|| {
        if BEFORE_BREAKS.load(Ordering::Relaxed) {
            segfault();
        }
        std::thread::sleep(Duration::from_millis(200));
        println!("processes ended");
    });
    module("d", || ()).join().unwrap();
    if how == "idle" {
        segfault();
    }
    runs::targets_run();
    let file = std::env::temp_dir().join(format!("slean-half-done-{}", std::process::id()));
    write_to(&file);
    std::fs::remove_file(&file).unwrap();
    let _b = module("b", wait);
    if how == "two-at-once" {
        // another fails while the build ends: it stays where it is
        let _ = module("a", || {
            std::thread::sleep(Duration::from_millis(200));
            std::process::abort()
        });
    }
    std::thread::sleep(Duration::from_millis(100));
    let _ = module("a", move || breaks(&how)).join();
    // (the case "held": `a` is over, stopped, and holds the lock)
    drop(HELD.lock());
    wait();
}

/// Locked by a run that stops ([`breaks`]).
static HELD: slean_base::sync::Mutex<u32> = slean_base::sync::Mutex::new(0);

/// Breaks the process in the way `how`.
fn breaks(how: &str) {
    match how {
        "signal" | "before-breaks" => segfault(),
        "two-at-once" => {
            std::thread::sleep(Duration::from_millis(100));
            segfault()
        }
        "c-abort" => std::process::abort(),
        "deep-in-c" => {
            std::hint::black_box(deep_in_c(0));
        }
        "machine" => {
            // no more than the process has now; then a block of 1 MiB at a time until the system
            // refuses one
            let pages = std::fs::read_to_string("/proc/self/statm").unwrap();
            let pages: u64 = pages.split(' ').next().unwrap().parse().unwrap();
            let limit = libc::rlimit {
                rlim_cur: pages * 4096,
                rlim_max: libc::RLIM_INFINITY,
            };
            // SAFETY: a limit of this process's own; blocks nobody uses.
            unsafe {
                libc::setrlimit(libc::RLIMIT_AS, &limit);
                loop {
                    std::hint::black_box(slean_rt_core::alloc::lean_alloc_object(1 << 20));
                }
            }
        }
        "held" => {
            let _held = HELD.lock().unwrap();
            slean_base::panic::abort()
        }
        // (an exit with a status, by a thread that can't stop: it holds what others wait for unseen)
        "exit" => {
            let _held = slean_base::sync::unseen();
            slean_rt_core::ending::run_exit(1, b"the module's own error\n")
        }
        "shell" => {
            let _held = slean_base::sync::unseen();
            slean_rt_core::ending::by_the_shell("the module's own error")
        }
        how => unreachable!("{how}"),
    }
}

/// spec 044 FR51: whatever breaks its process, a build goes on in a new one, more than once if it has to. There it's known
/// which runs had changed something outside, the one that raised the signal among them, and nothing of the others. Each
/// module that was running in the process has a note that it's to have its own. The new process has the descriptors that the
/// build was started with, and none that the build opened.
#[test]
fn a_build_that_a_run_breaks_starts_over() {
    let test = "a_build_that_a_run_breaks_starts_over";
    // a descriptor that the build is started with
    const GIVEN: i32 = 200;
    let Some(case) = case() else {
        let dir = std::env::temp_dir().join(format!("slean-over-{}", std::process::id()));
        for (how, signal, of, crashed) in [
            ("signal", "11", "slean: a: ", "Some(Crashed(11))"),
            ("c-abort", "6", "slean: a: ", "Some(Crashed(6))"),
            ("deep-in-c", "6", "slean: a: ", "Some(Crashed(6))"),
            ("machine", "6", "slean: ", "Some(Changed)"),
            ("held", "6", "slean: ", "Some(Changed)"),
            ("exit", "6", "slean: a: ", "Some(Crashed(6))"),
            ("shell", "6", "slean: a: ", "Some(Crashed(6))"),
        ] {
            std::fs::create_dir(&dir).unwrap();
            let out = child(test, &format!("{how} {}", dir.display()), None);
            let why = format!("{of}a module's run ended this build's process (signal {signal}).");
            assert!(out.contains(&why), "{how}: {out}");
            assert!(out.contains("d ended") && out.contains("e ended"), "{out}");
            assert!(
                !out.contains("b ended") && !out.contains("c ended"),
                "{out}"
            );
            // (`f` is a run that had changed nothing, and breaks the second process)
            let second = format!(
                "a {crashed}, b Some(Changed), c Some(Suspect), d Some(Changed), e None; notes a b c; open right"
            );
            let third = format!(
                "a {crashed}, b Some(Changed), c Some(Suspect), d Some(Changed), e None; notes a b c f; open right"
            );
            assert!(
                out.contains(&format!("process 2: {second}\n")),
                "{how}: {out}"
            );
            assert!(
                out.contains("slean: f: a module's run ended"),
                "{how}: {out}"
            );
            assert!(
                out.contains(&format!("process 3: {third}\n")),
                "{how}: {out}"
            );
            assert!(out.ends_with("exit status: 7"), "{how}: {out}");
            std::fs::remove_dir_all(&dir).unwrap();
        }
        return;
    };
    let (how, dir) = case.split_once(' ').unwrap();
    let (how, dir) = (how.to_string(), PathBuf::from(dir));
    // (which process of the build this one is)
    let process =
        (1..4).find(|n| std::fs::File::create_new(dir.join(format!("process{n}"))).is_ok());
    let process = process.unwrap();
    runs::read_environment();
    assert_eq!(std::env::var_os("SLEAN_INTERNAL_STARTED_OVER"), None);
    let note = |name: &str| Some(dir.join(format!("{name}.own-process")));
    if process > 1 {
        let before = ["a", "b", "c", "d", "e"].map(|m| format!("{m} {:?}", runs::before(m)));
        let noted = ["a", "b", "c", "d", "e", "f"].into_iter();
        let noted: Vec<&str> = noted.filter(|m| note(m).unwrap().exists()).collect();
        // SAFETY: reads descriptors' flags.
        let open = |fd| unsafe { libc::fcntl(fd, libc::F_GETFD) } >= 0;
        println!(
            "process {process}: {}; notes {}; open {}",
            before.join(", "),
            noted.join(" "),
            if open(GIVEN) && !open(GIVEN + 1) {
                "right"
            } else {
                "wrong"
            }
        );
    } else {
        use std::os::fd::AsRawFd as _;
        let opened = std::fs::File::open("/dev/null").unwrap();
        // SAFETY: a descriptor nobody else uses.
        unsafe { libc::dup2(opened.as_raw_fd(), GIVEN) };
    }
    start();
    if process == 3 {
        slean_rt_core::ending::process_exit(7)
    }
    // SAFETY: a descriptor nobody else uses, closed when a program starts.
    let closes = || unsafe { libc::fcntl(GIVEN, libc::F_DUPFD_CLOEXEC, GIVEN + 1) };
    if process == 1 {
        // (what the build itself opens after it was set up)
        runs::set_up(|| ());
        closes();
    } else {
        runs::set_up(|| ());
        let _ = module_with("f", note("f"), segfault).join();
        wait();
    }
    let file = dir.join("changed");
    let changes = {
        let file = file.clone();
        move || write_to(&file)
    };
    let (of_b, of_d) = (changes.clone(), changes.clone());
    let _b = module_with("b", note("b"), move || {
        of_b();
        wait()
    });
    let _c = module_with("c", note("c"), wait);
    module_with("d", note("d"), of_d).join().unwrap();
    module_with("e", note("e"), || ()).join().unwrap();
    std::thread::sleep(Duration::from_millis(100));
    let _ = module_with("a", note("a"), move || {
        changes();
        breaks(&how)
    })
    .join();
    drop(HELD.lock());
    wait();
}

/// spec 044 FR51: what a target's own code changed outside is not changed twice: a build that a module's run breaks after such
/// a change doesn't start over, but ends as one whose module failed. It does when the code only read, when the target is
/// done (its trace written), and when it was Lake's own work on a module.
#[test]
fn a_build_does_not_start_over_what_a_target_s_code_changed() {
    let test = "a_build_does_not_start_over_what_a_target_s_code_changed";
    let Some(case) = case() else {
        let target = Some("a target that isn't done had changed files or started a program");
        for (how, why_not) in [
            ("reads", None),
            ("traced", None),
            ("module", None),
            ("writes", target),
            ("fails", target),
            ("traced-then-writes", target),
            ("resolves-for-another", target),
            ("reads-its-input", Some("it had read its standard input")),
        ] {
            let file = std::env::temp_dir().join(format!("slean-target-{}", std::process::id()));
            let out = child(test, &format!("{how} {}", file.display()), None);
            let _ = std::fs::remove_file(&file);
            assert_eq!(
                out.contains("goes on here"),
                why_not.is_none(),
                "{how}: {out}"
            );
            if let Some(why) = why_not {
                let said = format!(
                    "error: a: a module's run ended this build (signal 11). It isn't started over, as {why}. What was left"
                );
                assert!(out.contains(&said), "{how}: {out}");
                assert!(out.ends_with("exit status: 1"), "{how}: {out}");
            }
        }
        return;
    };
    let (how, file) = case.split_once(' ').unwrap();
    let file = PathBuf::from(file);
    runs::read_environment();
    start();
    if file.exists() {
        println!("goes on here");
        slean_rt_core::ending::process_exit(0)
    }
    runs::set_up(|| ());
    // (before the targets: reading the workspace)
    write_to(&file);
    runs::targets_run();
    let writes = || write_to(&file);
    let done = |f: &dyn Fn()| {
        let _ = runs::until_traced(|| {
            f();
            Ok::<(), ()>(())
        });
    };
    match how {
        "reads" => {
            // SAFETY: a borrowed string and a mode.
            on(file.to_str().unwrap().as_bytes(), |p| unsafe {
                lean_io_prim_handle_mk(p, 0)
            });
        }
        "traced" => done(&|| done(&writes)),
        "module" => {
            let _again = runs::repeatable();
            done(&writes)
        }
        "writes" => writes(),
        "fails" => {
            let r = runs::until_traced(|| {
                writes();
                Err::<(), ()>(())
            });
            assert!(r.is_err());
        }
        "traced-then-writes" => {
            done(&writes);
            writes();
        }
        // (a target that waits for what Lake does, and runs where Lake says that it's done)
        "resolves-for-another" => {
            let _again = runs::repeatable();
            resolve_for(&file);
        }
        "reads-its-input" => read_a_line(),
        how => unreachable!("{how}"),
    }
    let _ = module("a", segfault).join();
    wait();
}

/// spec 044 FR51: a build that starts over waits for what Lake does for itself and may not be left half done, a program that it
/// runs for that included, and for what this one does after it. What may be done again is left where it is. Neither holds
/// the build up afterwards, whether it went well or not.
#[test]
fn a_build_that_starts_over_waits_for_what_goes_to_its_end() {
    let test = "a_build_that_starts_over_waits_for_what_goes_to_its_end";
    let Some(dir) = case() else {
        let dir = std::env::temp_dir().join(format!("slean-to-its-end-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let start = Instant::now();
        let out = child(test, dir.to_str().unwrap(), None);
        let took = start.elapsed();
        assert!(
            out.contains("waits for what Lake is fetching or unpacking"),
            "{out}"
        );
        assert!(out.contains("goes on here: fetched unpacked\n"), "{out}");
        assert!(out.ends_with("exit status: 0"), "{out}");
        // (three seconds for the program that is waited for, and not the ten for a thread without one)
        assert!((3000..9000).contains(&took.as_millis()), "{took:?}");
        std::fs::remove_dir_all(&dir).unwrap();
        return;
    };
    let dir = PathBuf::from(dir);
    runs::read_environment();
    start();
    if dir.join("begun").exists() {
        let there = ["fetched", "unpacked", "again"].into_iter();
        let there: Vec<&str> = there.filter(|f| dir.join(f).exists()).collect();
        println!("goes on here: {}", there.join(" "));
        slean_rt_core::ending::process_exit(0)
    }
    runs::set_up(|| ());
    runs::targets_run();
    // (a target that failed after both kinds of work, and one that did both)
    for whole in [true, false] {
        let _ = runs::until_traced(|| {
            let _lakes = if whole {
                runs::to_its_end()
            } else {
                runs::repeatable()
            };
            write_to(&dir.join("begun"));
            Err::<(), ()>(())
        });
    }
    let fetches = dir.clone();
    std::thread::spawn(move || {
        let _whole = runs::to_its_end();
        let fetched = fetches.join("fetched");
        let program = shell(&format!("sleep 3; echo > {}", fetched.display()), true);
        wait_for(program);
        // (in a build that has been ending for a while)
        wait_for(shell(&format!("test -e {}", fetched.display()), true));
        write_to(&fetches.join("unpacked"));
    });
    let does_again = dir.clone();
    std::thread::spawn(move || {
        let _again = runs::repeatable();
        wait_for(shell("sleep 4", true));
        write_to(&does_again.join("again"));
    });
    std::thread::sleep(Duration::from_millis(300));
    let _ = module("a", segfault).join();
    wait();
}

/// spec 044 FR51: the programs that ended with the process before are none of the new one's any more: each that nobody collects is one of the processes
/// that the system allows its user (spec 031 FR144). One that goes on, goes on.
#[test]
fn a_build_that_starts_over_has_no_ended_program_left() {
    let test = "a_build_that_starts_over_has_no_ended_program_left";
    let Some(file) = case() else {
        let file = std::env::temp_dir().join(format!("slean-left-{}", std::process::id()));
        let out = child(test, file.to_str().unwrap(), None);
        std::fs::remove_file(&file).unwrap();
        assert!(out.contains("goes on here: 0 left, one goes on\n"), "{out}");
        assert!(out.ends_with("exit status: 0"), "{out}");
        return;
    };
    let file = PathBuf::from(file);
    runs::read_environment();
    // The child of this process that has ended, if there's one (`Some(0)`: others go on). None without any.
    // SAFETY: `waitpid` writes nothing.
    let next = || match unsafe { libc::waitpid(-1, std::ptr::null_mut(), libc::WNOHANG) } {
        -1 => None,
        pid => Some(pid),
    };
    if file.exists() {
        let left = std::iter::from_fn(|| next().filter(|&pid| pid > 0)).count();
        let goes_on = next() == Some(0);
        println!(
            "goes on here: {left} left, {}",
            if goes_on {
                "one goes on"
            } else {
                "none goes on"
            }
        );
        start();
        slean_rt_core::ending::process_exit(0)
    }
    start();
    runs::set_up(|| ());
    write_to(&file);
    // (their output is read, so they end with the build; the last one's isn't)
    for _ in 0..5 {
        shell("exec sleep 600", true);
    }
    shell("exec sleep 5", false);
    let _ = module("a", segfault).join();
    wait();
}

/// Resolves a promise that a task waits for, which writes to `file` and runs on this thread (`sync := true`).
fn resolve_for(file: &Path) {
    extern "C" fn write_it(file: *mut lean_object, _value: *mut lean_object) -> *mut lean_object {
        // SAFETY: the address of a path that is never freed.
        write_to(unsafe { &*(lean::lean_unbox(file) as *const PathBuf) });
        lean::lean_box(0)
    }
    let file = Box::into_raw(Box::new(file.to_owned())) as usize;
    // SAFETY: a closure of arity 2 with one argument, a scalar; it and the promise's task move into the task, which lives
    // until it ran, and the value into the promise.
    unsafe {
        let write_it = lean::lean_alloc_closure(write_it as *mut core::ffi::c_void, 2, 1);
        lean::lean_closure_set(write_it, 0, lean::lean_box(file));
        let promise = slean_rt_core::task::lean_io_promise_new();
        lean::lean_mark_mt(promise);
        let result = (*lean::lean_to_promise(promise)).m_result as *mut lean_object;
        lean::lean_inc(result);
        slean_rt_core::task::lean_task_map_core(write_it, result, 0, true, true);
        slean_rt_core::task::lean_io_promise_resolve(lean::lean_box(0), promise);
    }
}

/// `(← IO.getStdin).getLine`.
fn read_a_line() {
    // SAFETY: the process's stream, whose fourth function takes the world.
    unsafe {
        let input = slean_rt_core::io::lean_get_stdin();
        let get_line = lean::lean_ctor_get(input, 3);
        lean::lean_inc(get_line);
        let line = slean_rt_core::apply::lean_apply_1(get_line, lean::lean_box(0));
        assert!(lean::lean_io_result_is_ok(line));
    }
}

/// Starts `sh -c script` with its output and error piped or `/dev/null`: the `IO.Process.Child`, never freed.
fn shell(script: &str, piped: bool) -> usize {
    let args = Owned::array(vec![Owned::string(b"-c"), Owned::string(script.as_bytes())]);
    let output = if piped { 0 } else { 2 };
    let fields = vec![
        Owned::ctor(0, vec![], &[2, output, output]),
        Owned::string(b"sh"),
        args,
        Owned::boxed(0),
        Owned::array(vec![]),
    ];
    let args = Owned::ctor(0, fields, &[1, 0]).into_raw();
    // SAFETY: an owned `SpawnArgs`; the result holds the child, which gets a reference of its own.
    unsafe {
        let r = slean_rt_core::process::lean_io_process_spawn(args);
        assert!(lean::lean_io_result_is_ok(r));
        let child = lean::lean_io_result_get_value(r);
        lean::lean_inc(child);
        lean::lean_dec(r);
        child as usize
    }
}

/// Waits for the program `child` ([`shell`]): its exit code.
fn wait_for(child: usize) -> u32 {
    // SAFETY: a configuration nobody reads and the child, borrowed.
    unsafe {
        let r = slean_rt_core::process::lean_io_process_child_wait(
            lean::lean_box(0),
            child as *mut lean_object,
        );
        lean::lean_unbox_uint32(lean::lean_io_result_get_value(r))
    }
}

/// spec 044 FR40: the programs a build needs end with it when a run breaks its process: one a thread waits
/// for, one whose output is read. One that ended before is told to nobody, and one nobody waits
/// for goes on. The build's end waits a second for one that doesn't end, and no longer.
#[test]
fn a_build_s_end_ends_the_programs_it_needs() {
    let test = "a_build_s_end_ends_the_programs_it_needs";
    if case().is_none() {
        let start = Instant::now();
        let out = child(test, "programs", None);
        assert!(
            out.contains("over: 7") && out.ends_with("exit status: 1"),
            "{out}"
        );
        // (less than the stubborn one takes by itself)
        let took = start.elapsed();
        assert!((1000..6000).contains(&took.as_millis()), "{took:?}");
        let dir = out.lines().find_map(|l| l.split_once("in ")).unwrap().1;
        let dir = PathBuf::from(dir);
        // (what goes on writes its file in the end, and the two that should have ended were started before it)
        let there = |f: &str| dir.join(f).exists();
        let begun = Instant::now();
        while !(there("left") && there("stubborn")) && begun.elapsed() < Duration::from_secs(60) {
            std::thread::sleep(Duration::from_millis(50));
        }
        std::thread::sleep(Duration::from_secs(1));
        let there = ["waited", "read", "left", "stubborn"].map(there);
        assert_eq!(there, [false, false, true, true], "{out}");
        std::fs::remove_dir_all(&dir).unwrap();
        return;
    }
    start();
    let dir = std::env::temp_dir().join(format!("slean-programs-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    println!("in {}", dir.display());
    runs::set_up(|| ());
    runs::targets_run();
    let script = |f: &str| format!("sleep 6; echo > {}", dir.join(f).display());
    println!("over: {}", wait_for(shell("exit 7", true)));
    let waited = shell(&script("waited"), false);
    let stubborn = shell(&format!("trap '' TERM; {}", script("stubborn")), true);
    std::thread::spawn(move || wait_for(waited));
    std::thread::spawn(move || wait_for(stubborn));
    shell(&script("read"), true);
    shell(&script("left"), false);
    std::thread::sleep(Duration::from_millis(300));
    let _ = module("a", segfault).join();
    wait();
}

/// spec 044 FR41: writing, making and deleting a file, starting a program and opening a socket are
/// effects; reading is none, nor what the run is there to write, nor its temporary files. A process
/// started for a run notes its effects for the build that started it.
#[test]
fn a_run_s_effects_are_noted_before_they_happen() {
    let test = "a_run_s_effects_are_noted_before_they_happen";
    if let Some(how) = case() {
        runs::read_environment();
        assert_eq!(std::env::var_os("SLEAN_INTERNAL_RUNS"), None);
        start();
        let dir = std::env::temp_dir().join(format!("slean-effects-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        effects_of(&how, &dir);
        std::fs::remove_dir_all(&dir).unwrap();
        return;
    }
    for (how, has) in [
        ("read", false),
        ("outputs", false),
        ("temporary", false),
        ("write", true),
        ("remove", true),
        ("beside", true),
        ("process", true),
        ("socket", true),
    ] {
        let run = runs::run(how, None).unwrap();
        assert!(!run.had_effects());
        let out = child(test, how, Some(run.variable()));
        assert!(out.ends_with("exit status: 0"), "{how}: {out}");
        assert_eq!(run.had_effects(), has, "{how}");
    }
}

fn effects_of(how: &str, dir: &Path) {
    let bytes = |p: &Path| p.to_str().unwrap().as_bytes().to_vec();
    // SAFETY (each): a borrowed string.
    let remove = |path: &[u8]| drop(on(path, |p| unsafe { lean_io_remove_file(p) }));
    let (olean, ilean) = (dir.join("Pk/Foo.olean"), dir.join("Pk/Foo.ilean"));
    std::fs::create_dir(dir.join("Pk")).unwrap();
    runs::writes_outputs_of(&[
        "Foo.lean".into(),
        "-o".into(),
        olean.to_str().unwrap().into(),
        "-i".into(),
        ilean.to_str().unwrap().into(),
    ]);
    match how {
        "read" => {
            std::fs::write(dir.join("x"), "x").unwrap();
            // SAFETY: a borrowed string and a mode.
            on(&bytes(&dir.join("x")), |p| unsafe {
                lean_io_prim_handle_mk(p, 0)
            });
        }
        "outputs" => {
            write_to(&olean);
            write_to(&ilean);
            write_to(&dir.join("Pk/Foo.olean.private"));
            remove(&bytes(&ilean));
        }
        "temporary" => {
            // SAFETY: owned results of functions without arguments.
            let (file, inside) = unsafe {
                (
                    Owned::from_raw(lean_io_create_tempfile()),
                    Owned::from_raw(lean_io_create_tempdir()),
                )
            };
            remove(file.borrow().field(0).field(1).str_bytes().unwrap());
            let made = inside.borrow().field(0).str_bytes().unwrap().to_vec();
            let inside = [made.as_slice(), b"/x"].concat();
            write_to(Path::new(std::str::from_utf8(&inside).unwrap()));
            remove(&inside);
            // SAFETY: a borrowed string.
            on(&made, |p| unsafe { lean_io_remove_dir(p) });
        }
        "write" => write_to(&dir.join("x")),
        "remove" => {
            std::fs::write(dir.join("x"), "x").unwrap();
            remove(&bytes(&dir.join("x")));
        }
        // (`Foo` is the module's, `Foob` is not)
        "beside" => write_to(&dir.join("Pk/Foob.olean")),
        "process" => {
            let text = |s: &str| Owned::string(s.as_bytes());
            let empty = || Owned::array(vec![]);
            // `{ cmd := "true" }`, its standard streams inherited
            let streams = Owned::ctor(0, vec![], &[1, 1, 1]);
            let none = Owned::boxed(0);
            let fields = vec![streams, text("true"), empty(), none, empty()];
            let args = Owned::ctor(0, fields, &[1, 0]).into_raw();
            // SAFETY: an owned `SpawnArgs`; an owned result.
            let r = unsafe { Owned::from_raw(slean_rt_core::process::lean_io_process_spawn(args)) };
            assert_eq!(r.borrow().ctor_tag(), Some(0));
        }
        "socket" => {
            // SAFETY: an owned result.
            drop(unsafe { Owned::from_raw(slean_rt_core::uv::tcp::lean_uv_tcp_new()) });
        }
        how => unreachable!("{how}"),
    }
}
