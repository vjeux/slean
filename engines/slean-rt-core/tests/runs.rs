//! A build whose process a module's run broke goes on in a new one, or ends and says whose run it was; what a run
//! changes outside is noted (spec 044 FR40, FR41, FR51). Each case is a child process, a small build.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

mod in_a_child;
#[path = "in_a_child/memory.rs"]
mod memory;
#[path = "in_a_child/program.rs"]
mod program;

use in_a_child::{case, child, on, start, wait_for, write_to};
use slean_rt_core::io::lean_io_prim_handle_mk;
use slean_rt_core::lean::{self, lean_object};
use slean_rt_core::runs;
use slean_rt_core::session::Session;
use slean_rt_core::stop::run_apart;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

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

/// Whether the child that said `out` has ended with the exit code `code`.
fn ends_with(out: &str, code: u8) -> bool {
    let what = if cfg!(windows) { "code" } else { "status" };
    out.ends_with(&format!("exit {what}: {code}"))
}

/// The standard streams of a program whose output is read, and of one whose output goes nowhere.
const READ: [u8; 3] = [2, 0, 0];
const ALONE: [u8; 3] = [2, 2, 2];

/// What a wild write does.
fn segfault() {
    // SAFETY: none: the fault is what the test is for.
    unsafe { std::ptr::null_mut::<u64>().add(64).write_volatile(1) }
}

/// What a compiler puts where a program can't go on. (x86-64 would go on behind it all the same, once it's handled; ARM64 comes to it again.)
fn trap() {
    // SAFETY: none: the trap is what the test is for.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        std::arch::asm!("int3");
        #[cfg(target_arch = "aarch64")]
        std::arch::asm!("brk #1");
    }
}

/// How a build says that a run of its did this: the signal's number, or Windows' for the same.
fn by(signal: i32) -> String {
    match (cfg!(windows), signal) {
        (false, _) => format!("signal {signal}"),
        (_, SEGFAULT) => "exception 0xc0000005".into(),
        (_, TRAP) => "exception 0x80000003".into(),
        (_, ABORT) => "exception 0xc0000409".into(),
        (_, 0) => "exception 0x".into(),
        _ => unreachable!("{signal}"),
    }
}

/// The exit code of a process that ends of it.
fn code_of(signal: i32) -> i32 {
    match (cfg!(windows), signal) {
        (false, _) => 128 + signal,
        (_, SEGFAULT) => 0xC000_0005_u32 as i32,
        (_, TRAP) => 0x8000_0003_u32 as i32,
        _ => 0xC000_0409_u32 as i32,
    }
}

const SEGFAULT: i32 = 11;
const TRAP: i32 = 5;
const ABORT: i32 = 6;

fn wait() {
    std::thread::sleep(Duration::from_secs(600))
}

/// The C library writes a number at every level: the stack ends in that library's code.
#[inline(never)]
fn deep_in_c(n: u64) -> i32 {
    let mut buf = [0u8; 64];
    // SAFETY: writes at most 64 bytes, a NUL among them.
    #[cfg(unix)]
    unsafe {
        libc::snprintf(buf.as_mut_ptr().cast(), 64, c"%.17g".as_ptr(), n as f64)
    };
    // SAFETY: as above: 17 digits.
    #[cfg(windows)]
    unsafe {
        unsafe extern "C" {
            fn _gcvt(number: f64, digits: i32, to: *mut std::ffi::c_char) -> *mut std::ffi::c_char;
        }
        _gcvt(n as f64, 17, buf.as_mut_ptr().cast());
    }
    if n == u64::MAX {
        return 0;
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
            ("signal", SEGFAULT, "error: a: "),
            ("trap", TRAP, "error: a: "),
            ("c-abort", ABORT, "error: a: "),
            ("deep-in-c", ABORT, "error: a: "),
            ("machine", ABORT, "error: "),
            ("held", ABORT, "error: "),
            ("exit", ABORT, "error: a: "),
            ("two-at-once", 0, "error: a: "),
            ("two-aborts", ABORT, "error: a: "),
            ("before-breaks", SEGFAULT, "error: a: "),
            ("before-breaks-behind-an-abort", ABORT, "error: a: "),
            ("assertion", ABORT, "error: a: "),
        ] {
            let start = Instant::now();
            let out = child(test, how);
            assert!(out.contains("d ended") && !out.contains("b ended"), "{out}");
            // (of two at once either may be the first)
            let by = by(signal);
            let by = by.strip_suffix('0').filter(|_| signal == 0).unwrap_or(&by);
            let why = format!("{of}a module's run ended this build ({by}");
            assert!(out.contains(&why), "{how}: {out}");
            assert!(out.contains("a target that isn't done had"), "{how}: {out}");
            assert!(ends_with(&out, 1), "{how}: {out}");
            assert_eq!(
                out.contains("processes ended"),
                !how.starts_with("before-breaks"),
                "{how}: {out}"
            );
            assert!(start.elapsed() < Duration::from_secs(50), "{how}");
        }
        for (how, signal) in [("idle", SEGFAULT), ("idle-trap", TRAP)] {
            let out = child(test, how);
            let ended = match cfg!(windows) {
                true => format!("\nexit code: {:#x}", code_of(signal)),
                false => format!("\nsignal: {signal}"),
            };
            let ended = out.contains(&ended);
            let says = |what| out.contains(what);
            assert!(
                ended && !says("ended this build") && !says("went on"),
                "{how}: {out}"
            );
        }
        return;
    };
    start();
    static BEFORE_BREAKS: AtomicBool = AtomicBool::new(false);
    BEFORE_BREAKS.store(how.starts_with("before-breaks"), Ordering::Relaxed);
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
    if how == "idle-trap" {
        trap();
        println!("went on");
        return;
    }
    runs::targets_run();
    let file = std::env::temp_dir().join(format!("slean-half-done-{}", std::process::id()));
    write_to(&file);
    std::fs::remove_file(&file).unwrap();
    let _b = module("b", wait);
    if ["two-at-once", "two-aborts"].contains(&&*how) {
        // another fails while the build ends: it stays where it is
        let _ = module("a", || {
            std::thread::sleep(Duration::from_millis(200));
            // SAFETY: the process's end.
            unsafe { libc::abort() }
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
        // (what ends a Rust program at once on ARM64)
        "trap" => trap(),
        // SAFETY: the process's end.
        "c-abort" | "two-aborts" | "before-breaks-behind-an-abort" => unsafe { libc::abort() },
        // (what a module's own C code ends with that's compiled with assertions)
        // SAFETY: two texts that end with a zero.
        "assertion" => unsafe {
            slean_rt_core::object::lean_notify_assert(c"a.c".as_ptr(), 1, c"0".as_ptr())
        },
        "deep-in-c" => {
            std::hint::black_box(deep_in_c(0));
        }
        "machine" => {
            // no more than the process has now; then a block of 1 MiB at a time until the system
            // refuses one
            let _taken = memory::leave(0);
            loop {
                // SAFETY: a block nobody uses.
                unsafe { std::hint::black_box(slean_rt_core::alloc::lean_alloc_object(1 << 20)) };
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
    let Some(case) = case() else {
        let dir = std::env::temp_dir().join(format!("slean-over-{}", std::process::id()));
        // (whether it's known which of them it was)
        for (how, signal, is_known) in [
            ("signal", SEGFAULT, true),
            ("trap", TRAP, true),
            ("c-abort", ABORT, true),
            ("deep-in-c", ABORT, true),
            ("machine", ABORT, false),
            ("held", ABORT, false),
            ("exit", ABORT, true),
            ("shell", ABORT, true),
        ] {
            let (of, crashed) = match is_known {
                true => ("a: ", format!("Some(Crashed({}))", code_of(signal))),
                false => ("", "Some(Changed)".into()),
            };
            std::fs::create_dir(&dir).unwrap();
            let out = child(test, &format!("{how} {}", dir.display()));
            let why = format!(
                "slean: {of}a module's run ended this build's process ({}).",
                by(signal)
            );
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
            assert!(ends_with(&out, 7), "{how}: {out}");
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
        println!(
            "process {process}: {}; notes {}; open {}",
            before.join(", "),
            noted.join(" "),
            if given::is_right() { "right" } else { "wrong" }
        );
    } else {
        given::opens();
    }
    start();
    if process == 3 {
        slean_rt_core::ending::process_exit(7)
    }
    if process == 1 {
        // (what the build itself opens after it was set up)
        runs::set_up(|| ());
        given::opens_one_more();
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

/// A descriptor that a build is started with, and one that it opens itself.
#[cfg(unix)]
mod given {
    const GIVEN: i32 = 200;

    pub fn opens() {
        use std::os::fd::AsRawFd as _;
        let opened = std::fs::File::open("/dev/null").unwrap();
        // SAFETY: a descriptor nobody else uses.
        unsafe { libc::dup2(opened.as_raw_fd(), GIVEN) };
    }

    pub fn opens_one_more() {
        // SAFETY: a descriptor nobody else uses, closed when a program starts.
        unsafe { libc::fcntl(GIVEN, libc::F_DUPFD_CLOEXEC, GIVEN + 1) };
    }

    pub fn is_right() -> bool {
        // SAFETY: reads descriptors' flags.
        let open = |fd| unsafe { libc::fcntl(fd, libc::F_GETFD) } >= 0;
        open(GIVEN) && !open(GIVEN + 1)
    }
}

/// (On Windows it's the starter that has all that the first one was started with.)
#[cfg(windows)]
mod given {
    pub fn opens() {}
    pub fn opens_one_more() {}
    pub fn is_right() -> bool {
        true
    }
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
            let out = child(test, &format!("{how} {}", file.display()));
            let _ = std::fs::remove_file(&file);
            assert_eq!(
                out.contains("goes on here"),
                why_not.is_none(),
                "{how}: {out}"
            );
            if let Some(why) = why_not {
                let said = format!(
                    "error: a: a module's run ended this build ({}). It isn't started over, as {why}. What was left",
                    by(SEGFAULT)
                );
                assert!(out.contains(&said), "{how}: {out}");
                assert!(ends_with(&out, 1), "{how}: {out}");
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
    program::is_one();
    let Some(dir) = case() else {
        let dir = std::env::temp_dir().join(format!("slean-to-its-end-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let start = Instant::now();
        let out = child(test, dir.to_str().unwrap());
        let took = start.elapsed();
        assert!(
            out.contains("waits for what Lake is fetching or unpacking"),
            "{out}"
        );
        assert!(out.contains("goes on here: fetched unpacked\n"), "{out}");
        assert!(ends_with(&out, 0), "{out}");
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
        let fetched = fetched.display();
        let steps = ["sleep 3000", &format!("write {fetched}")];
        wait_for(program::start(test, &steps, READ));
        // (in a build that has been ending for a while)
        let has = program::start(test, &[&format!("has {fetched}")], READ);
        assert_eq!(wait_for(has), 0);
        write_to(&fetches.join("unpacked"));
    });
    let does_again = dir.clone();
    std::thread::spawn(move || {
        let _again = runs::repeatable();
        wait_for(program::start(test, &["sleep 4000"], READ));
        write_to(&does_again.join("again"));
    });
    std::thread::sleep(Duration::from_millis(300));
    let _ = module("a", segfault).join();
    wait();
}

/// spec 044 FR51: the programs that ended with the process before are none of the new one's any more: each that nobody collects is one of the processes
/// that the system allows its user (spec 031 FR144). One that goes on, goes on. (On Windows a program that has ended is nobody's once its handles are closed.)
#[test]
#[cfg(unix)]
fn a_build_that_starts_over_has_no_ended_program_left() {
    let test = "a_build_that_starts_over_has_no_ended_program_left";
    program::is_one();
    let Some(file) = case() else {
        let file = std::env::temp_dir().join(format!("slean-left-{}", std::process::id()));
        let out = child(test, file.to_str().unwrap());
        std::fs::remove_file(&file).unwrap();
        assert!(out.contains("goes on here: 0 left, one goes on\n"), "{out}");
        assert!(ends_with(&out, 0), "{out}");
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
        program::start(test, &["sleep 600000"], READ);
    }
    program::start(test, &["sleep 5000"], ALONE);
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

/// spec 044 FR40: the programs a build needs end with it when a run breaks its process: one a thread waits
/// for, one whose output is read. One that ended before is told to nobody, and one nobody waits
/// for goes on. The build's end waits a second for one that doesn't end, and no longer. (Windows asks none.)
#[test]
fn a_build_s_end_ends_the_programs_it_needs() {
    let test = "a_build_s_end_ends_the_programs_it_needs";
    program::is_one();
    if case().is_none() {
        let start = Instant::now();
        let out = child(test, "programs");
        assert!(out.contains("over: 7") && ends_with(&out, 1), "{out}");
        // (less than the stubborn one takes by itself)
        let took = start.elapsed();
        let least = if cfg!(windows) { 0 } else { 1000 };
        assert!((least..6000).contains(&took.as_millis()), "{took:?}");
        let dir = out.lines().find_map(|l| l.split_once("in ")).unwrap().1;
        let dir = PathBuf::from(dir);
        // (what goes on writes its file in the end, and the two that should have ended were started before it)
        let there = |f: &str| dir.join(f).exists();
        let begun = Instant::now();
        let all = || there("left") && (there("stubborn") || cfg!(windows));
        while !all() && begun.elapsed() < Duration::from_secs(60) {
            std::thread::sleep(Duration::from_millis(50));
        }
        std::thread::sleep(Duration::from_secs(1));
        let there = ["waited", "read", "left", "stubborn"].map(there);
        assert_eq!(there, [false, false, true, !cfg!(windows)], "{out}");
        std::fs::remove_dir_all(&dir).unwrap();
        return;
    }
    start();
    let dir = std::env::temp_dir().join(format!("slean-programs-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    println!("in {}", dir.display());
    runs::set_up(|| ());
    runs::targets_run();
    let starts = |first: &str, file: &str, streams: [u8; 3]| {
        let writes = format!("write {}", dir.join(file).display());
        program::start(test, &[first, "sleep 6000", &writes], streams)
    };
    let ends = program::start(test, &["exit 7"], READ);
    println!("over: {}", wait_for(ends));
    let waited = starts("sleep 0", "waited", ALONE);
    let stubborn = starts("stay", "stubborn", READ);
    std::thread::spawn(move || wait_for(waited));
    std::thread::spawn(move || wait_for(stubborn));
    starts("sleep 0", "read", READ);
    starts("sleep 0", "left", ALONE);
    std::thread::sleep(Duration::from_millis(300));
    let _ = module("a", segfault).join();
    wait();
}
