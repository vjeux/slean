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

/// The child's stderr: a panic `boom` under `env`, with a demangler that marks every frame.
fn child_stderr(env: &[(&str, &str)]) -> String {
    let mut c = std::process::Command::new(std::env::current_exe().unwrap());
    c.args(["--exact", NAME, "--nocapture"])
        .env("SLEAN_BT_CHILD", "1")
        .env_remove("LEAN_BACKTRACE")
        .env_remove("LEAN_BACKTRACE_RAW");
    for (k, v) in env {
        c.env(k, v);
    }
    let out = c.output().unwrap();
    assert_eq!(out.status.code(), Some(1), "exit on panic");
    String::from_utf8_lossy(&out.stderr).into_owned()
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
        let msg = std::ffi::CString::new("boom").unwrap();
        // SAFETY: a fresh owned message and a boxed default value, as `panic!` passes them.
        unsafe {
            let m = slean_rt_core::string::lean_mk_string(msg.as_ptr());
            slean_rt_core::object::lean_panic_fn(slean_rt_core::lean::lean_box(0), m);
        }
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
