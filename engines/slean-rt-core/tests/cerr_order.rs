//! What a dying process printed, and in what order (spec 010 FR14, FR15): this binary links
//! slean-rt-core alone.
#![cfg(feature = "abi")]

use std::io::Read;

/// A child that prints "out before" to the C library's `stdout`, a pipe here, which buffers it, then
/// ends as `how` says: its standard output and error, both into that pipe, and its exit status.
fn child(how: &str, env: &[(&str, &str)]) -> (String, std::process::ExitStatus) {
    let (mut r, w) = std::io::pipe().unwrap();
    let mut c = std::process::Command::new(std::env::current_exe().unwrap());
    c.args(["--exact", "a_dying_process_loses_no_output", "--nocapture"])
        .env("SLEAN_CERR_CHILD", how)
        .env("LEAN_BACKTRACE", "0")
        .env_remove("LEAN_ABORT_ON_PANIC")
        .envs(env.iter().copied())
        .stdout(w.try_clone().unwrap())
        .stderr(w);
    let mut child = c.spawn().unwrap();
    // the pipe ends with the child
    drop(c);
    let mut out = String::new();
    r.read_to_string(&mut out).unwrap();
    // (as the C library of Windows ends its lines)
    let out = out.replace("\r\n", "\n");
    (out, child.wait().unwrap())
}

/// The exit code of a process that aborts: none on Unix, where it's a signal.
const ABORTS: Option<i32> = if cfg!(windows) {
    Some(0xC000_0409_u32 as i32)
} else {
    None
};

fn die(how: &str) -> ! {
    // SAFETY: a NUL-terminated string to the C library's own `stdout`; a fresh owned message and a
    // boxed default value, as `panic!` passes them; a size no system gives.
    unsafe {
        #[cfg(unix)]
        let stdout = {
            unsafe extern "C" {
                // Darwin's `stdout` is a macro over `__stdoutp` (as slean-rt-core's io.rs links it).
                #[cfg_attr(target_vendor = "apple", link_name = "__stdoutp")]
                static mut stdout: *mut libc::FILE;
            }
            stdout
        };
        #[cfg(windows)]
        let stdout = {
            unsafe extern "C" {
                fn __acrt_iob_func(index: u32) -> *mut libc::FILE;
            }
            __acrt_iob_func(1)
        };
        libc::fputs(c"out before\n".as_ptr(), stdout);
        match how {
            "internal" => slean_rt_core::object::internal_panic(b"after"),
            "damaged" => slean_rt_core::object::damaged("A.slean".as_ref(), "it says two things"),
            "panic" => {
                let m = slean_rt_core::string::lean_mk_string(c"boom".as_ptr());
                slean_rt_core::object::lean_panic_fn(slean_rt_core::lean::lean_box(0), m);
            }
            _ => {
                std::hint::black_box(slean_rt_core::alloc::lean_alloc_object(1 << 60));
            }
        }
    }
    unreachable!("{how} ends the process")
}

/// spec 010 FR14, FR15: what a program printed before the runtime ends its process is written, and
/// where Lean writes it. `INTERNAL PANIC` and out of memory (`fprintf`, then `exit`): after the
/// message. A panic under `LEAN_ABORT_ON_PANIC` (`std::cerr`, whose write flushes `stdout`): before
/// it. slean lost the output in the last two.
#[test]
fn a_dying_process_loses_no_output() {
    if let Ok(how) = std::env::var("SLEAN_CERR_CHILD") {
        die(&how);
    }
    let abort = [("LEAN_ABORT_ON_PANIC", "1")];
    for (how, env, before, message) in [
        ("internal", &[][..], false, "INTERNAL PANIC: after"),
        ("oom", &[], false, "INTERNAL PANIC: out of memory"),
        ("panic", &abort, true, "boom"),
    ] {
        let (out, status) = child(how, env);
        let (o, e) = (out.find("out before"), out.find(message));
        assert!(o.is_some() && e.is_some(), "{how}: {out}");
        assert_eq!(o < e, before, "{how}: {out}");
        let ends = if env.is_empty() { Some(1) } else { ABORTS };
        assert_eq!(status.code(), ends, "{how}: {status}");
        // a program's standard error is Lean's: no line of slean's own
        assert!(!out.contains("slean:"), "{how}: {out}");
    }
    // an internal panic that aborts loses `stdout`, as Lean's `abort` does (macOS's writes it out first)
    for how in ["internal", "oom"] {
        let (out, status) = child(how, &abort);
        assert!(out.contains("INTERNAL PANIC: "), "{how}: {out}");
        let is_kept = cfg!(target_os = "macos");
        assert_eq!(out.contains("out before"), is_kept, "{how}: {out}");
        assert_eq!(status.code(), ABORTS, "{how}: {status}");
    }
}

/// spec 017 FR74: a module's file that is found damaged once nobody can be given an error any more ends the process with exit
/// code 1, after what the program printed, and says which file it is and what's wrong with it: no panic, and no signal, with
/// `LEAN_ABORT_ON_PANIC` neither.
#[test]
fn a_damaged_file_ends_the_process_with_its_name() {
    for env in [&[][..], &[("LEAN_ABORT_ON_PANIC", "1")]] {
        let (out, status) = child("damaged", env);
        assert_eq!(status.code(), Some(1), "{status}: {out}");
        let says = "out before\nerror: failed to read 'A.slean': it says two things\n";
        assert!(out.ends_with(says), "{out}");
    }
}
