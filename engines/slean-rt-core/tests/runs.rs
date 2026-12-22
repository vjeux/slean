//! A build whose process a module's run broke ends and says whose run it was; what a run changes outside is
//! noted (spec 044 FR40, FR41). Each case is a child process, a small build.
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
        let run = runs::run(name).unwrap();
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
/// wait for what a stopped session holds each end the build, once what ends the processes of its
/// other modules ran: with status 1, and saying whose run it was, where one was. So does a second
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
            ("two-at-once", "", "error: a: "),
            ("before-breaks", "11", "error: a: "),
        ] {
            let start = Instant::now();
            let out = child(test, how, None);
            assert!(out.contains("d ended") && !out.contains("b ended"), "{out}");
            let why = format!("{of}a module's run ended this build (signal {signal}");
            assert!(out.contains(&why), "{how}: {out}");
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
    let _b = module("b", wait);
    if how == "two-at-once" {
        // another fails while the build ends: it stays where it is
        let _ = module("a", || {
            std::thread::sleep(Duration::from_millis(200));
            std::process::abort()
        });
    }
    std::thread::sleep(Duration::from_millis(100));
    static LOCK: slean_base::sync::Mutex<u32> = slean_base::sync::Mutex::new(0);
    let a = module("a", move || match how.as_str() {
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
            let _held = LOCK.lock().unwrap();
            slean_base::panic::abort()
        }
        how => unreachable!("{how}"),
    });
    let _ = a.join();
    // (the case "held": `a` is over, stopped, and holds the lock)
    drop(LOCK.lock());
    wait();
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
        assert!(slean_rt_core::lean::lean_io_result_is_ok(r));
        let child = slean_rt_core::lean::lean_io_result_get_value(r);
        slean_rt_core::lean::lean_inc(child);
        slean_rt_core::lean::lean_dec(r);
        child as usize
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
        let took = start.elapsed();
        assert!((1000..3000).contains(&took.as_millis()), "{took:?}");
        let dir = out.lines().find_map(|l| l.split_once("in ")).unwrap().1;
        let dir = PathBuf::from(dir);
        std::thread::sleep(Duration::from_secs(4));
        let there = ["waited", "read", "left", "stubborn"].map(|f| dir.join(f).exists());
        assert_eq!(there, [false, false, true, true], "{out}");
        std::fs::remove_dir_all(&dir).unwrap();
        return;
    }
    start();
    let dir = std::env::temp_dir().join(format!("slean-programs-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    println!("in {}", dir.display());
    runs::set_up(|| ());
    let script = |f: &str| format!("sleep 3; echo > {}", dir.join(f).display());
    let wait_for = |child: usize| {
        // SAFETY: a configuration nobody reads and the child, borrowed.
        unsafe {
            let r = slean_rt_core::process::lean_io_process_child_wait(
                slean_rt_core::lean::lean_box(0),
                child as *mut lean_object,
            );
            slean_rt_core::lean::lean_unbox_uint32(slean_rt_core::lean::lean_io_result_get_value(r))
        }
    };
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
        let run = runs::run(how).unwrap();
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
