//! A Lean panic's backtrace as object.cpp's `print_backtrace` prints it (spec 010 FR48): each frame
//! through the backtrace demangler (`lean_demangle_bt_line_cstr`'s role, slean-lean's
//! `Lean.Compiler.NameDemangling` port, registered at startup) unless `LEAN_BACKTRACE_RAW` is
//! set, on glibc and macOS as stock's (`__GLIBC__ || __APPLE__`); none under `LEAN_BACKTRACE=0`.
#![cfg(feature = "abi")]
#![cfg(any(all(target_os = "linux", target_env = "gnu"), target_os = "macos"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

const NAME: &str = "panic_backtraces_go_through_the_demangler_unless_raw";

/// The test `name` in a process of its own, under `env`.
fn child(name: &str, env: &[(&str, &str)]) -> std::process::Output {
    let mut c = std::process::Command::new(std::env::current_exe().unwrap());
    c.args(["--exact", name, "--nocapture"])
        .env("SLEAN_BT_CHILD", "1")
        .env_remove("LEAN_BACKTRACE")
        .env_remove("LEAN_BACKTRACE_RAW");
    for (k, v) in env {
        c.env(k, v);
    }
    c.output().unwrap()
}

/// The child's stderr: a panic `boom` under `env`, with a demangler that marks every frame.
fn child_stderr(env: &[(&str, &str)]) -> String {
    let out = child(NAME, env);
    assert_eq!(out.status.code(), Some(1), "exit on panic");
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// `panic! "boom"`.
fn boom() {
    // SAFETY: a fresh owned message and a boxed default value, as `panic!` passes them.
    unsafe {
        let m = slean_rt_core::string::lean_mk_string(c"boom".as_ptr());
        slean_rt_core::object::lean_panic_fn(slean_rt_core::lean::lean_box(0), m);
    }
}

/// The frame lines after "backtrace:".
fn frames(stderr: &str) -> Vec<&str> {
    let after = stderr.split("boom\nbacktrace:\n").nth(1).unwrap_or("");
    after
        .lines()
        .filter(|l| !l.is_empty() && *l != "...")
        .collect()
}

/// spec 010 FR48: frames go through the demangler by default, `LEAN_BACKTRACE_RAW` prints them as
/// `backtrace_symbols` wrote them, and `LEAN_BACKTRACE=0` prints no backtrace.
#[test]
fn panic_backtraces_go_through_the_demangler_unless_raw() {
    if std::env::var_os("SLEAN_BT_CHILD").is_some() {
        slean_rt_core::object::set_backtrace_demangler(|l| Some(format!("demangled {l}")));
        slean_rt_core::object::lean_set_exit_on_panic(true);
        boom();
        unreachable!("exit on panic");
    }
    let demangled = child_stderr(&[]);
    let fs = frames(&demangled);
    assert!(!fs.is_empty(), "{demangled}");
    assert!(
        fs.iter().all(|l| l.starts_with("demangled ")),
        "{demangled}"
    );
    let raw = child_stderr(&[("LEAN_BACKTRACE_RAW", "1")]);
    let fs = frames(&raw);
    assert!(!fs.is_empty(), "{raw}");
    assert!(fs.iter().all(|l| !l.starts_with("demangled ")), "{raw}");
    let none = child_stderr(&[("LEAN_BACKTRACE", "0")]);
    assert!(
        none.contains("boom") && !none.contains("backtrace:"),
        "{none}"
    );
}

/// How often the C library was asked what an address is.
#[cfg(target_os = "linux")]
static ASKED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// The C library's `backtrace_symbols`, counted: this program's definition comes first.
#[cfg(target_os = "linux")]
#[unsafe(no_mangle)]
unsafe extern "C" fn backtrace_symbols(
    addresses: *const *mut libc::c_void,
    size: libc::c_int,
) -> *mut *mut libc::c_char {
    type Its =
        unsafe extern "C" fn(*const *mut libc::c_void, libc::c_int) -> *mut *mut libc::c_char;
    ASKED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    // SAFETY: the next definition of this name, the C library's, called as this one was.
    unsafe {
        let its = libc::dlsym(libc::RTLD_NEXT, c"backtrace_symbols".as_ptr());
        core::mem::transmute::<*mut libc::c_void, Its>(its)(addresses, size)
    }
}

/// spec 010 FR82: a panic that comes again from the same place says the same, and only the frames in other files than the
/// program's own are looked up again.
#[cfg(target_os = "linux")]
#[test]
fn a_panic_s_frames_are_looked_up_once() {
    use std::sync::atomic::Ordering;
    if std::env::var_os("SLEAN_BT_CHILD").is_some() {
        // (a number that the compiler doesn't know: unrolled, the loop would panic at three places)
        for _ in 0..std::hint::black_box(3) {
            let before = ASKED.load(Ordering::SeqCst);
            boom();
            println!("asked {}", ASKED.load(Ordering::SeqCst) - before);
        }
        return;
    }
    let out = child(
        "a_panic_s_frames_are_looked_up_once",
        &[("LEAN_BACKTRACE_RAW", "1")],
    );
    let (said, error) = (String::from_utf8(out.stdout), String::from_utf8(out.stderr));
    let (said, error) = (said.unwrap(), error.unwrap());
    let asked = said
        .lines()
        .filter_map(|l| l.split("asked ").nth(1)?.parse().ok());
    let asked: Vec<usize> = asked.collect();
    let panics: Vec<Vec<&str>> = error
        .split("boom\nbacktrace:\n")
        .skip(1)
        .map(|p| p.lines().filter(|l| !l.is_empty()).collect())
        .collect();
    assert_eq!((asked.len(), panics.len()), (3, 3), "{said}{error}");
    assert!(panics.iter().all(|p| *p == panics[0]), "{error}");
    let own = std::env::current_exe().unwrap();
    let is_own = |l: &&&str| l.starts_with(own.to_str().unwrap());
    let (all, others) = (
        panics[0].len(),
        panics[0].iter().filter(|l| !is_own(l)).count(),
    );
    assert!(others < all, "{error}");
    // (and once for the program's own file)
    assert_eq!(asked, [all + 1, others, others], "{said}{error}");
}
