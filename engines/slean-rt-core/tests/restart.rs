//! A build whose process a module's run broke goes on in a new one, and runs nothing twice that had
//! changed something outside (spec 044 FR40, FR41). Each case is a child process, a small build,
//! which the process that replaces it reports on.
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
use slean_rt_core::lean::lean_object;
use slean_rt_core::restart;
use slean_rt_core::session::Session;
use slean_rt_core::stop::run_apart;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// Runs this binary's test `test` as a child on `case`, with the variable a build starts it with, if
/// it does: what it printed, then how it ended.
fn child(test: &str, case: &str, variable: Option<(&str, String)>) -> String {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env("SLEAN_RESTART_CASE", case)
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
    std::env::var("SLEAN_RESTART_CASE").ok()
}

fn start() {
    slean_base::panic::install_hook();
    slean_rt_core::stack_overflow::replace_rust_handler();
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
        slean_rt_core::lean::lean_dec(path);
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
    std::thread::spawn(move || {
        let run = restart::run(name).unwrap();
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

/// spec 044 FR40, FR41: a run that raises a fatal signal, one the C library aborts, a machine out of
/// memory and a wait for what a stopped session holds each replace the build's process, once what
/// is finished was written: the new one knows which runs had changed something outside, the one that
/// raised the signal among them, and nothing of those that had not, whether they were going on or
/// over; it has the descriptors the build was started with and none the build opened. A failure to
/// write what is finished replaces the process all the same; the second process ends as any, and so
/// does one of whose runs none is going on.
#[test]
fn a_build_one_run_breaks_goes_on_in_a_new_process() {
    let test = "a_build_one_run_breaks_goes_on_in_a_new_process";
    let Some(how) = case() else {
        for (how, signal, crashed, written) in [
            ("signal", 11, "Some(Crashed(11))", true),
            ("c-abort", 6, "Some(Crashed(6))", true),
            ("deep-in-c", 6, "Some(Crashed(6))", true),
            ("machine", 6, "Some(Broken)", true),
            ("held", 6, "Some(Broken)", true),
            ("two-at-once", 11, "Some(Crashed(11))", true),
            ("write-breaks", 11, "Some(Crashed(11))", false),
        ] {
            let start = Instant::now();
            let out = child(test, how, None);
            assert!(out.contains("d ended") && out.contains("e ended"), "{out}");
            assert!(
                !out.contains("b ended") && !out.contains("c ended"),
                "{out}"
            );
            assert_eq!(out.contains("written"), written, "{how}: {out}");
            let new = out.split("replaced: ").nth(1);
            let new = new.unwrap_or_else(|| panic!("{how}: {out}"));
            let left = format!(
                "{signal}; a {crashed}, b Some(Broken), c None, d Some(Broken), e None; descriptors right"
            );
            assert!(new.starts_with(&left), "{how}: {out}");
            // the second process ended of its own signal
            assert!(new.contains("\nsignal: 11"), "{how}: {out}");
            assert!(start.elapsed() < Duration::from_secs(50), "{how}");
        }
        let out = child(test, "idle", None);
        assert!(
            out.contains("\nsignal: 11") && !out.contains("replaced"),
            "{out}"
        );
        return;
    };
    // a descriptor the build is started with, and one it opens
    const GIVEN: i32 = 200;
    let opened = std::fs::File::open("/dev/null").unwrap();
    restart::read_environment();
    if let Some(signal) = restart::replaced() {
        // SAFETY: reads descriptors' flags.
        let open = |fd| unsafe { libc::fcntl(fd, libc::F_GETFD) } >= 0;
        println!(
            "replaced: {signal}; a {:?}, b {:?}, c {:?}, d {:?}, e {:?}; descriptors {}",
            restart::left("a"),
            restart::left("b"),
            restart::left("c"),
            restart::left("d"),
            restart::left("e"),
            if open(GIVEN) && !open(GIVEN + 1) {
                "right"
            } else {
                "wrong"
            }
        );
        assert_eq!(std::env::var_os("SLEAN_INTERNAL_REPLACED"), None);
        start();
        restart::set_up(|| println!("written again"));
        let _ = module("a", segfault).join();
        unreachable!("a second replacement");
    }
    use std::os::fd::AsRawFd as _;
    // SAFETY: two descriptors nobody else uses.
    unsafe {
        libc::dup2(opened.as_raw_fd(), GIVEN);
        start();
        libc::fcntl(opened.as_raw_fd(), libc::F_DUPFD_CLOEXEC, GIVEN + 1);
    }
    static WRITE_BREAKS: AtomicBool = AtomicBool::new(false);
    WRITE_BREAKS.store(how == "write-breaks", Ordering::Relaxed);
    restart::set_up(|| {
        if WRITE_BREAKS.load(Ordering::Relaxed) {
            segfault();
        }
        std::thread::sleep(Duration::from_millis(200));
        println!("written");
    });
    if how == "idle" {
        module("d", || ()).join().unwrap();
        segfault();
    }
    let file = std::env::temp_dir().join(format!("slean-restart-{}", std::process::id()));
    let effect = {
        let file = file.clone();
        move || write_to(&file)
    };
    let (of_b, of_d) = (effect.clone(), effect.clone());
    let _b = module("b", move || {
        of_b();
        wait()
    });
    let _c = module("c", wait);
    module("d", of_d).join().unwrap();
    module("e", || ()).join().unwrap();
    if how == "two-at-once" {
        // two more fail while what is finished is written: each stays where it is
        for _ in 0..2 {
            let _ = module("c", || {
                std::thread::sleep(Duration::from_millis(200));
                std::process::abort()
            });
        }
    }
    std::thread::sleep(Duration::from_millis(100));
    static LOCK: slean_base::sync::Mutex<u32> = slean_base::sync::Mutex::new(0);
    let a = module("a", move || {
        effect();
        std::fs::remove_file(&file).unwrap();
        match how.as_str() {
            "signal" | "write-breaks" | "two-at-once" => segfault(),
            "c-abort" => std::process::abort(),
            "deep-in-c" => {
                std::hint::black_box(deep_in_c(0));
            }
            "machine" => {
                // no more than the process has now, which leaves the next one as much; then a block of
                // 1 MiB at a time until the system refuses one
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
                let _held = LOCK.lock().unwrap();
                slean_base::panic::abort()
            }
            how => unreachable!("{how}"),
        }
    });
    let _ = a.join();
    // (the case "held": `a` is over, stopped, and holds the lock)
    drop(LOCK.lock());
    wait();
}

/// Starts `sh -c script`, as a target's code does, its output piped: whether it started, and what the
/// error says when it didn't. Its output is read (`breaks`: up to its first part, where the thread
/// stops for good) and its end waited for.
fn target_runs(script: &str, breaks: bool) -> Result<(), String> {
    use slean_rt_core::io::lean_io_prim_handle_read;
    use slean_rt_core::lean::*;
    let args = vec![Owned::string(b"-c"), Owned::string(script.as_bytes())];
    // `{ cmd := "sh", args, stdin := .null, stdout := .piped }`
    let fields = vec![
        Owned::ctor(0, vec![], &[2, 0, 1]),
        Owned::string(b"sh"),
        Owned::array(args),
        Owned::boxed(0),
        Owned::array(vec![]),
    ];
    let args = Owned::ctor(0, fields, &[1, 0]).into_raw();
    // SAFETY: an owned `SpawnArgs`; the child's fields are borrowed from its result.
    unsafe {
        let r = slean_rt_core::process::lean_io_process_spawn(args);
        if !lean_io_result_is_ok(r) {
            // `IO.Error.userError`
            let r = Owned::from_raw(r);
            let text = r.borrow().field(0).field(0);
            return Err(String::from_utf8_lossy(text.str_bytes().unwrap()).into_owned());
        }
        let child = lean_ctor_get(r, 0);
        let out = lean_ctor_get(child, 1);
        loop {
            let part = lean_io_prim_handle_read(out, 4096);
            if lean_sarray_size(lean_ctor_get(part, 0)) == 0 {
                break;
            }
            if breaks {
                wait();
            }
        }
        lean_dec(slean_rt_core::process::lean_io_process_child_wait(
            lean_box(0),
            child,
        ));
    }
    Ok(())
}

/// spec 044 FR47: a command one of the build's targets started is run once, whatever it does and
/// whether it was over: the process that is replaced waits for its end, reads what it prints even
/// though the thread that should broke with it, and the new one doesn't start it again, but says
/// so. One not started yet runs there, and so does again what was started before the targets.
#[test]
fn a_target_s_command_runs_once_though_the_build_starts_over() {
    let test = "a_target_s_command_runs_once_though_the_build_starts_over";
    let Some(log) = case() else {
        let log = std::env::temp_dir().join(format!("slean-commands-{}", std::process::id()));
        let out = child(test, log.to_str().unwrap(), None);
        assert!(out.contains("all well"), "{out}");
        assert!(out.contains("waiting for the commands"), "{out}");
        let ran = std::fs::read_to_string(&log).unwrap();
        std::fs::remove_file(&log).unwrap();
        assert_eq!(ran, "before\nover\nstart\nend\nbefore\nnew\n", "{out}");
        return;
    };
    restart::read_environment();
    start();
    let before = format!("echo before >> {log}");
    let over = format!("echo over >> {log}");
    // more than a pipe holds, then two seconds
    let long = format!(
        "echo start >> {log}; head -c 300000 /dev/zero; sleep 2; head -c 300000 /dev/zero; echo end >> {log}"
    );
    if restart::replaced().is_some() {
        target_runs(&before, false).unwrap();
        restart::targets_run();
        for command in [&over, &long] {
            let e = target_runs(command, false).unwrap_err();
            assert!(e.contains("not started again in this build"), "{e}");
        }
        target_runs(&format!("echo new >> {log}"), false).unwrap();
        println!("all well");
        slean_rt_core::io::process_exit(0)
    }
    restart::set_up(|| ());
    target_runs(&before, false).unwrap();
    restart::targets_run();
    target_runs(&over, false).unwrap();
    let _module = module("m", wait);
    let _target = std::thread::spawn(move || target_runs(&long, true));
    std::thread::sleep(Duration::from_millis(500));
    let _ = module("a", segfault).join();
    wait();
}

/// spec 044 FR47: what a target's own code changed outside is not changed twice: a build that a module's
/// run breaks after such a change doesn't start over, but ends as one whose module failed, saying
/// which. It starts over when the code only read, when the target is done (its trace written),
/// and when it was Lake's own work on a module.
#[test]
fn a_build_does_not_start_over_what_a_target_s_code_changed() {
    let test = "a_build_does_not_start_over_what_a_target_s_code_changed";
    let Some(how) = case() else {
        for (how, starts_over) in [
            ("reads", true),
            ("traced", true),
            ("module", true),
            ("writes", false),
            ("fails", false),
            ("traced-then-writes", false),
        ] {
            let out = child(test, how, None);
            assert_eq!(out.contains("started over"), starts_over, "{how}: {out}");
            if !starts_over {
                let why = "error: a: a module's run ended this build's process (signal 11)";
                assert!(out.contains(why), "{how}: {out}");
                assert!(out.ends_with("exit status: 1"), "{how}: {out}");
            }
        }
        return;
    };
    restart::read_environment();
    start();
    if restart::replaced().is_some() {
        println!("started over");
        slean_rt_core::io::process_exit(0)
    }
    restart::set_up(|| ());
    let file = std::env::temp_dir().join(format!("slean-target-{}", std::process::id()));
    // (before the targets: reading the workspace)
    write_to(&file);
    restart::targets_run();
    let writes = || write_to(&file);
    let done = |f: &dyn Fn()| {
        let _ = restart::until_traced(|| {
            f();
            Ok::<(), ()>(())
        });
    };
    match how.as_str() {
        "reads" => {
            // SAFETY: a borrowed string and a mode.
            on(file.to_str().unwrap().as_bytes(), |p| unsafe {
                lean_io_prim_handle_mk(p, 0)
            });
        }
        "traced" => done(&|| done(&writes)),
        "module" => {
            let _again = restart::repeatable();
            done(&writes)
        }
        "writes" => writes(),
        "fails" => {
            let r = restart::until_traced(|| {
                writes();
                Err::<(), ()>(())
            });
            assert!(r.is_err());
        }
        "traced-then-writes" => {
            done(&writes);
            writes();
        }
        how => unreachable!("{how}"),
    }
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
        restart::read_environment();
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
        let run = restart::run(how).unwrap();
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
    restart::writes_outputs_of(&[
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
