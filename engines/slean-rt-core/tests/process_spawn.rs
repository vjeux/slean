//! `IO.Process.spawn` on Unix (spec 010 FR50, spec 036 FR3): a child started by `posix_spawnp` sees
//! what the request sets up, and one that cannot start is the spawn's error, as in Lean v4.37.0
//! (uv/process.cpp). This binary
//! links slean-rt-core alone and builds the `SpawnArgs` objects here, as Lean lays them out.
#![cfg(all(feature = "abi", target_os = "linux"))]

use core::ffi::c_char;
use slean_rt_core::io::lean_io_prim_handle_read;
use slean_rt_core::lean::*;
use slean_rt_core::process::{lean_io_process_child_wait, lean_io_process_spawn};
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

const PIPED: u8 = 0;
const INHERIT: u8 = 1;
const NUL: u8 = 2;

/// A fresh Lean string.
unsafe fn string(s: &str) -> lean_obj_res {
    let c = std::ffi::CString::new(s).unwrap();
    // SAFETY: a NUL-terminated C string the call copies.
    unsafe { lean_mk_string(c.as_ptr() as *const c_char) }
}

/// A fresh `Option` of `v`: `none` for `None`.
unsafe fn option(v: Option<lean_obj_res>) -> lean_obj_res {
    // SAFETY: `Option.some v`, a fresh constructor owning `v`; `none` is the scalar 0.
    unsafe {
        match v {
            None => lean_box(0),
            Some(v) => {
                let o = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(o, 0, v);
                o
            }
        }
    }
}

/// What a child did: its exit code and the bytes of its standard output (piped).
struct Ran {
    exit: u32,
    stdout: Vec<u8>,
}

/// `IO.Process.spawn {cmd, args, cwd, env, inheritEnv, setsid, stdin := NUL, stdout := PIPED,
/// stderr}` then its output read to the end and its exit waited for; `Err` with the errno the
/// spawn failed with.
fn spawn(
    cmd: &str,
    args: &[&str],
    cwd: Option<&str>,
    env: &[(&str, Option<&str>)],
    inherit_env: bool,
    setsid: bool,
    stderr: u8,
) -> Result<Ran, ()> {
    // SAFETY: a `SpawnArgs` built as Lean lays it out (its stdio config's three `UInt8` modes,
    // five object fields, then `inheritEnv` and `setsid` as `UInt8`s at scalar offset 5 * 8),
    // passed owned; the result's `Child` read as Lean lays it out (three handles, the pid), its
    // stdout handle read to the end, then waited for and released.
    unsafe {
        let cfg = lean_alloc_ctor(0, 0, 3);
        lean_ctor_set_uint8(cfg, 0, NUL);
        lean_ctor_set_uint8(cfg, 1, PIPED);
        lean_ctor_set_uint8(cfg, 2, stderr);
        let mut arr = lean_mk_empty_array();
        for a in args {
            arr = lean_array_push(arr, string(a));
        }
        let mut envs = lean_mk_empty_array();
        for (k, v) in env {
            let pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, string(k));
            lean_ctor_set(pair, 1, option(v.map(|v| string(v))));
            envs = lean_array_push(envs, pair);
        }
        let sa = lean_alloc_ctor(0, 5, 2);
        lean_ctor_set(sa, 0, cfg);
        lean_ctor_set(sa, 1, string(cmd));
        lean_ctor_set(sa, 2, arr);
        lean_ctor_set(sa, 3, option(cwd.map(|d| string(d))));
        lean_ctor_set(sa, 4, envs);
        lean_ctor_set_uint8(sa, 5 * 8, inherit_env as u8);
        lean_ctor_set_uint8(sa, 5 * 8 + 1, setsid as u8);
        let r = lean_io_process_spawn(sa);
        if !lean_io_result_is_ok(r) {
            lean_dec(r);
            return Err(());
        }
        let child = lean_io_result_get_value(r);
        let out = lean_ctor_get(child, 1);
        let mut stdout = Vec::new();
        loop {
            let rr = lean_io_prim_handle_read(out, 1 << 16);
            assert!(lean_io_result_is_ok(rr));
            let a = lean_io_result_get_value(rr);
            let n = lean_sarray_size(a);
            stdout.extend_from_slice(std::slice::from_raw_parts(lean_sarray_cptr(a), n));
            lean_dec(rr);
            if n == 0 {
                break;
            }
        }
        let w = lean_io_process_child_wait(lean_box(0), child);
        assert!(lean_io_result_is_ok(w));
        let exit = lean_unbox_uint32(lean_io_result_get_value(w));
        lean_dec(w);
        lean_dec(r);
        Ok(Ran { exit, stdout })
    }
}

fn sh(script: &str) -> Vec<&str> {
    vec!["-c", script]
}

/// spec 010 FR50: a spawned child runs in the given directory, with the given variables set and
/// unset over this process's environment (or only them), its standard error at `/dev/null` or
/// piped, in a session of its own when asked, with every signal at its default action and none
/// blocked (spec 036 FR3: v4.36 left `SIGPIPE` ignored); a program that cannot run and a directory
/// that cannot be entered are the spawn's error (v4.36's child reported them, exit code 255).
#[test]
fn a_spawned_child_sees_what_its_request_sets_up() {
    // SAFETY: once, before any Lean object of this test: the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let dir = std::env::temp_dir().join(format!("slean-spawn-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let dir_s = dir.canonicalize().unwrap().to_string_lossy().into_owned();
    // SAFETY: set before any thread of this test reads the environment.
    unsafe {
        std::env::set_var("SLEAN_SPAWN_KEEP", "kept");
        std::env::set_var("SLEAN_SPAWN_DROP", "dropped");
    }
    // Directory, overrides and unsets over the inherited environment.
    let r = spawn(
        "sh",
        &sh(r#"pwd; echo "$SLEAN_SPAWN_KEEP ${SLEAN_SPAWN_DROP-unset} $SLEAN_SPAWN_NEW""#),
        Some(&dir_s),
        &[
            ("SLEAN_SPAWN_DROP", None),
            ("SLEAN_SPAWN_NEW", Some("one")),
            ("SLEAN_SPAWN_NEW", Some("new")),
            // spec 036 FR3: no names of a variable: skipped (as entries they would set `A` and none)
            ("SLEAN_SPAWN_KEEP=x", Some("y")),
            ("", Some("z")),
        ],
        true,
        false,
        INHERIT,
    )
    .unwrap();
    assert_eq!(r.exit, 0);
    assert_eq!(
        String::from_utf8(r.stdout).unwrap(),
        format!("{dir_s}\nkept unset new\n")
    );
    // Only the given variables.
    let r = spawn(
        "/bin/sh",
        &sh(r#"echo "${SLEAN_SPAWN_KEEP-none} $ONLY""#),
        None,
        &[("ONLY", Some("only"))],
        false,
        false,
        INHERIT,
    )
    .unwrap();
    assert_eq!(String::from_utf8(r.stdout).unwrap(), "none only\n");
    // Standard error at `/dev/null`, and the exit code.
    let r = spawn(
        "sh",
        &sh("echo err >&2; echo out; exit 3"),
        None,
        &[],
        true,
        false,
        NUL,
    )
    .unwrap();
    assert_eq!((r.exit, r.stdout.as_slice()), (3, &b"out\n"[..]));
    // A session of its own: its session id is its pid.
    let r = spawn(
        "sh",
        &sh(r#"set -- $(cat /proc/$$/stat); [ "$6" = "$1" ] && echo leader"#),
        None,
        &[],
        true,
        true,
        INHERIT,
    )
    .unwrap();
    assert_eq!(String::from_utf8(r.stdout).unwrap(), "leader\n");
    // Every signal at its default action, though this process ignores `SIGPIPE` (`initialize_io`),
    // and none blocked, though this thread blocks one.
    // SAFETY: this thread's own signal mask, restored below.
    let old = unsafe {
        let (mut set, mut old): (libc::sigset_t, libc::sigset_t) = core::mem::zeroed();
        libc::sigemptyset(&mut set);
        libc::sigaddset(&mut set, libc::SIGUSR1);
        libc::pthread_sigmask(libc::SIG_BLOCK, &set, &mut old);
        old
    };
    let r = spawn(
        "sh",
        &sh(r#"grep -E '^Sig(Ign|Blk)' /proc/$$/status"#),
        None,
        &[],
        true,
        false,
        INHERIT,
    )
    .unwrap();
    // SAFETY: the mask this thread had.
    unsafe { libc::pthread_sigmask(libc::SIG_SETMASK, &old, core::ptr::null_mut()) };
    let s = String::from_utf8(r.stdout).unwrap();
    let field = |name: &str| {
        let v = s.lines().find_map(|l| l.strip_prefix(name)).unwrap();
        u64::from_str_radix(v.trim(), 16).unwrap()
    };
    assert_eq!(field("SigIgn:") & 0x7fff_ffff, 0, "{s}");
    assert_eq!(field("SigBlk:"), 0, "{s}");
    // A file without a shebang is run by the shell (uv/process.cpp's `retry_spawn_with_shell`).
    let script = dir.join("no-shebang");
    std::fs::write(&script, "echo \"by sh: $1\"\n").unwrap();
    std::fs::set_permissions(&script, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let r = spawn(
        &script.to_string_lossy(),
        &["arg"],
        None,
        &[],
        true,
        false,
        INHERIT,
    )
    .unwrap();
    assert_eq!(String::from_utf8(r.stdout).unwrap(), "by sh: arg\n");
    // A program that cannot run, and a directory that cannot be entered: the spawn's error.
    assert!(spawn("slean-no-such-program", &[], None, &[], true, false, PIPED).is_err());
    assert!(
        spawn(
            "sh",
            &sh("echo ran"),
            Some("/nonexistent/slean"),
            &[],
            true,
            false,
            INHERIT,
        )
        .is_err()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 010 FR73: the program a command names is the first in the child's own `PATH`, whatever this
/// process's holds; without one, the system's; a directory relative to the child's own counts from
/// there; one that isn't there is the spawn's error. A name that is none sets nothing, and one set again
/// keeps its place.
#[test]
fn a_child_runs_the_program_its_own_path_names() {
    use std::os::unix::fs::PermissionsExt as _;
    // SAFETY: once per process (idempotent): the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let dir = std::env::temp_dir().join(format!("slean-spawn-path-{}", std::process::id()));
    let top = dir.to_string_lossy().into_owned();
    for (d, mode) in [("a", 0o755), ("rel", 0o755), ("no", 0o644)] {
        std::fs::create_dir_all(dir.join(d)).unwrap();
        let tool = dir.join(d).join("basename");
        slean_test_env::script(&tool, &format!("#!/bin/sh\necho {d}\n"));
        std::fs::set_permissions(&tool, std::fs::Permissions::from_mode(mode)).unwrap();
    }
    let ran = |path: Option<&str>, inherit: bool| {
        let cwd = Some(top.as_str());
        let env = [("PATH", path)];
        spawn("basename", &["/x/system"], cwd, &env, inherit, false, NUL)
            .map(|r| (r.exit, String::from_utf8(r.stdout).unwrap()))
    };
    let own = std::env::var("PATH").unwrap();
    let ok = |s: &str| Ok((0, format!("{s}\n")));
    for inherit in [true, false] {
        assert_eq!(ran(Some(&own), inherit), ok("system"));
        assert_eq!(ran(Some(&format!("{top}/a:{own}")), inherit), ok("a"));
        assert_eq!(ran(Some(&format!("{top}/no:{top}/a")), inherit), ok("a"));
        assert_eq!(ran(Some(&format!("rel:{top}/a")), inherit), ok("rel"));
        assert_eq!(ran(None, inherit), ok("system"));
        assert_eq!(ran(Some(&format!("{top}/no")), inherit), Err(()));
        assert_eq!(ran(Some("/nonexistent"), inherit), Err(()));
    }
    let vars = [
        ("A=B", Some("c")),
        ("", Some("x")),
        ("A", Some("1")),
        ("B", Some("2")),
        ("A", Some("3")),
        ("B", None),
        ("C", Some("4")),
        ("B", Some("5")),
    ];
    let r = spawn("/usr/bin/env", &[], None, &vars, false, false, NUL).unwrap();
    assert_eq!(String::from_utf8(r.stdout).unwrap(), "A=3\nC=4\nB=5\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 044 FR7: a child of a session inherits the session's standard streams: it reads the session's
/// input, and what it prints goes where the session's own output goes, in the order it was written (the
/// process's streams once got it: a module's `#eval` that ran a program printed past `lake build`'s
/// log). Of a program that can't start nothing is printed: it is the spawn's error.
#[test]
fn a_child_of_a_session_has_the_session_s_streams() {
    use slean_rt_core::io::lean_get_stdout;
    use std::io::{Read as _, Seek as _, Write as _};
    // SAFETY: once per process (idempotent): the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let file = |name: &str| {
        let p = std::env::temp_dir().join(format!("slean-spawn-{name}-{}", std::process::id()));
        let options = &mut std::fs::File::options();
        let f = options.read(true).write(true).create(true).truncate(true);
        let f = f.open(&p).unwrap();
        std::fs::remove_file(&p).unwrap();
        f
    };
    let (mut input, mut out, mut err) = (file("in"), file("out"), file("err"));
    input.write_all(b"the session's input\n").unwrap();
    input.rewind().unwrap();
    let session = slean_rt_core::session::Session::new();
    for (i, f) in [&input, &out, &err].into_iter().enumerate() {
        session.capture(i, f.try_clone().unwrap()).unwrap();
    }
    session
        .run(|| {
            // SAFETY: requests as `spawn` builds them, every stream inherited, the children waited
            // for and released; the session's output stream's `putStr` (field 4) applied to a fresh
            // string.
            unsafe {
                for (cmd, args) in [
                    ("sh", sh("cat; echo out; echo err >&2")),
                    ("no-such", vec![]),
                ] {
                    let stream = lean_get_stdout();
                    let put = lean_ctor_get(stream, 4);
                    lean_inc(put);
                    lean_dec(lean_apply_2(put, string("before; "), lean_box(0)));
                    lean_dec(stream);
                    let cfg = lean_alloc_ctor(0, 0, 3);
                    for i in 0..3 {
                        lean_ctor_set_uint8(cfg, i, INHERIT);
                    }
                    let mut arr = lean_mk_empty_array();
                    for a in args {
                        arr = lean_array_push(arr, string(a));
                    }
                    let sa = lean_alloc_ctor(0, 5, 2);
                    lean_ctor_set(sa, 0, cfg);
                    lean_ctor_set(sa, 1, string(cmd));
                    lean_ctor_set(sa, 2, arr);
                    lean_ctor_set(sa, 3, option(None));
                    lean_ctor_set(sa, 4, lean_mk_empty_array());
                    lean_ctor_set_uint8(sa, 5 * 8, 1);
                    lean_ctor_set_uint8(sa, 5 * 8 + 1, 0);
                    let r = lean_io_process_spawn(sa);
                    assert_eq!(lean_io_result_is_ok(r), cmd == "sh");
                    if lean_io_result_is_ok(r) {
                        lean_dec(lean_io_process_child_wait(
                            lean_box(0),
                            lean_io_result_get_value(r),
                        ));
                    }
                    lean_dec(r);
                }
            }
        })
        .unwrap();
    let read = |f: &mut std::fs::File| {
        let mut s = String::new();
        f.rewind().unwrap();
        f.read_to_string(&mut s).unwrap();
        s
    };
    assert_eq!(read(&mut out), "before; the session's input\nout\nbefore; ");
    assert_eq!(read(&mut err), "err\n");
}

/// spec 010 FR1: `kill` of the `Child` that `takeStdin` gives ends what `kill` of the first one ends, with `setsid` the
/// whole group: since v4.37.0 both hold the same process. (Before, Lean didn't take the flag over, and what the child had
/// started went on.)
#[test]
fn kill_after_take_stdin_ends_the_whole_group() {
    use slean_rt_core::process::{
        lean_io_process_child_kill, lean_io_process_child_take_stdin, lean_io_process_child_wait,
    };
    use std::io::{BufRead as _, Read as _};
    // SAFETY: once per process (idempotent): the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    for take in [false, true] {
        let (theirs, ours) = std::io::pipe().unwrap();
        let fd = std::os::fd::AsRawFd::as_raw_fd(&ours);
        // SAFETY: the test's own pipe, which the child is to have too.
        unsafe { libc::fcntl(fd, libc::F_SETFD, 0) };
        // (the shell's own child writes a line when it's there, and one more after a second, unless it's killed. By the descriptor's name: some shells take one digit alone for its number)
        let to = format!("/dev/fd/{fd}");
        let script = format!("(echo there >{to}; sleep 1; echo alive >{to}) & wait");
        // SAFETY: a `SpawnArgs` as `spawn` builds it (stdin piped, the rest inherited, `setsid`); the child's entries are
        // called with its config (unused: `box 0`) and the child, as their Lean signatures declare.
        unsafe {
            let cfg = lean_alloc_ctor(0, 0, 3);
            lean_ctor_set_uint8(cfg, 0, PIPED);
            lean_ctor_set_uint8(cfg, 1, INHERIT);
            lean_ctor_set_uint8(cfg, 2, INHERIT);
            let mut arr = lean_mk_empty_array();
            arr = lean_array_push(arr, string("-c"));
            arr = lean_array_push(arr, string(&script));
            let sa = lean_alloc_ctor(0, 5, 2);
            lean_ctor_set(sa, 0, cfg);
            lean_ctor_set(sa, 1, string("sh"));
            lean_ctor_set(sa, 2, arr);
            lean_ctor_set(sa, 3, option(None));
            lean_ctor_set(sa, 4, lean_mk_empty_array());
            lean_ctor_set_uint8(sa, 5 * 8, 1);
            lean_ctor_set_uint8(sa, 5 * 8 + 1, 1);
            let r = lean_io_process_spawn(sa);
            assert!(lean_io_result_is_ok(r));
            drop(ours);
            let mut lines = std::io::BufReader::new(theirs);
            let mut said = String::new();
            lines.read_line(&mut said).unwrap();
            assert_eq!(said, "there\n");
            let mut child = lean_io_result_get_value(r);
            lean_inc(child);
            lean_dec(r);
            if take {
                let taken = lean_io_process_child_take_stdin(lean_box(0), child);
                assert!(lean_io_result_is_ok(taken));
                child = lean_ctor_get(lean_io_result_get_value(taken), 1);
                lean_inc(child);
                lean_dec(taken);
            }
            let killed = lean_io_process_child_kill(lean_box(0), child, 1);
            assert!(lean_io_result_is_ok(killed));
            lean_dec(killed);
            lean_dec(lean_io_process_child_wait(lean_box(0), child));
            lean_dec(child);
            said.clear();
            lines.read_to_string(&mut said).unwrap();
            assert_eq!(said, "", "take {take}");
        }
    }
}

/// spec 003 FR19: a running child's entries over the frame (`pid`, `tryWait`, `takeStdin`, `kill`,
/// `wait`): a sleeping child has its pid and has not exited; its stdin taken, the new `Child` has
/// the same pid and no stdin; killed, its exit code is `128 +` the signal: `SIGKILL`, or `SIGTERM`
/// without `force`. spec 036 FR3 (v4.37): the exit code stays, for every later `wait` and `tryWait`,
/// and a kill after the exit is no error.
#[test]
fn a_running_child_is_polled_killed_and_reaped() {
    kill_a_running_child(1, 128 + 9);
    kill_a_running_child(0, 128 + 15);
}

fn kill_a_running_child(force: u8, exit: u32) {
    use slean_rt_core::process::{
        lean_io_process_child_kill, lean_io_process_child_pid, lean_io_process_child_take_stdin,
        lean_io_process_child_try_wait,
    };
    // SAFETY: once per process (idempotent): the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    // SAFETY: a `SpawnArgs` as `spawn` builds it (stdin piped, stdout and stderr inherited), the
    // child's entries called with its config (unused: `box 0`) and the child, borrowed or owned as
    // their Lean signatures declare.
    unsafe {
        let cfg = lean_alloc_ctor(0, 0, 3);
        lean_ctor_set_uint8(cfg, 0, PIPED);
        lean_ctor_set_uint8(cfg, 1, INHERIT);
        lean_ctor_set_uint8(cfg, 2, INHERIT);
        let mut arr = lean_mk_empty_array();
        arr = lean_array_push(arr, string("30"));
        let sa = lean_alloc_ctor(0, 5, 2);
        lean_ctor_set(sa, 0, cfg);
        lean_ctor_set(sa, 1, string("sleep"));
        lean_ctor_set(sa, 2, arr);
        lean_ctor_set(sa, 3, option(None));
        lean_ctor_set(sa, 4, lean_mk_empty_array());
        lean_ctor_set_uint8(sa, 5 * 8, 1);
        lean_ctor_set_uint8(sa, 5 * 8 + 1, 0);
        let r = lean_io_process_spawn(sa);
        assert!(lean_io_result_is_ok(r));
        let child = lean_io_result_get_value(r);
        lean_inc(child);
        lean_dec(r);
        let pid = lean_io_process_child_pid(lean_box(0), child);
        assert!(pid > 0);
        let t = lean_io_process_child_try_wait(lean_box(0), child);
        assert!(lean_io_result_is_ok(t));
        assert_eq!(lean_io_result_get_value(t), lean_box(0), "still running");
        lean_dec(t);
        // (which takes a reference to the child; this one keeps its own)
        lean_inc(child);
        let taken = lean_io_process_child_take_stdin(lean_box(0), child);
        assert!(lean_io_result_is_ok(taken));
        let pair = lean_io_result_get_value(taken);
        let child2 = lean_ctor_get(pair, 1);
        assert_eq!(lean_io_process_child_pid(lean_box(0), child2), pid);
        assert_eq!(lean_ctor_get(child2, 0), lean_box(0), "no stdin left");
        assert!(!lean_is_scalar(lean_ctor_get(pair, 0)), "the stdin handle");
        let k = lean_io_process_child_kill(lean_box(0), child2, force);
        assert!(lean_io_result_is_ok(k));
        lean_dec(k);
        let w = lean_io_process_child_wait(lean_box(0), child2);
        assert!(lean_io_result_is_ok(w));
        assert_eq!(lean_unbox_uint32(lean_io_result_get_value(w)), exit);
        lean_dec(w);
        let w = lean_io_process_child_wait(lean_box(0), child);
        assert_eq!(lean_unbox_uint32(lean_io_result_get_value(w)), exit);
        lean_dec(w);
        let again = lean_io_process_child_try_wait(lean_box(0), child2);
        assert!(lean_io_result_is_ok(again));
        let some = lean_io_result_get_value(again);
        assert_eq!(lean_unbox_uint32(lean_ctor_get(some, 0)), exit);
        lean_dec(again);
        let k = lean_io_process_child_kill(lean_box(0), child2, force);
        assert!(lean_io_result_is_ok(k), "nothing left to kill");
        lean_dec(k);
        lean_dec(taken);
        lean_dec(child);
    }
}

/// spec 036 FR3: v4.37's `initialize_io` connects a standard stream that is closed when the process
/// starts to the null device: the next file opened would otherwise take its number, be read as the
/// standard input, and be passed to children as theirs.
#[test]
fn a_closed_standard_stream_is_the_null_device() {
    if std::env::var_os("SLEAN_SPAWN_CLOSED").is_some() {
        // Closed here: Rust's own startup opens the null device on a standard stream it finds closed.
        // SAFETY: once, in a process of its own, before any other use of the runtime; nothing reads
        // its standard input.
        unsafe {
            libc::close(0);
            slean_rt_core::init::lean_initialize_runtime_module();
        }
        let at = std::fs::read_link("/proc/self/fd/0");
        println!("fd 0 is {at:?}");
        return;
    }
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "a_closed_standard_stream_is_the_null_device"])
        .arg("--nocapture")
        .env("SLEAN_SPAWN_CLOSED", "1")
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(s.contains(r#"fd 0 is Ok("/dev/null")"#), "{s}");
}

/// spec 010 FR50: a child started by `fork` (a file without `#!`, which only the shell runs) has `/dev/null` as the standard
/// stream asked for it, and no other descriptor of `/dev/null` left open: the one it opened is closed once it's the stream.
#[test]
fn a_forked_child_keeps_no_extra_null_device() {
    // SAFETY: once, before any Lean object of this test: the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let dir = std::env::temp_dir().join(format!("slean-spawn-null-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let script = dir.join("fds");
    // (each of the shell's descriptors, by what it names; no `#!`: so the shell runs it, after `fork`)
    // (the descriptor that lists the directory is gone by the time it's read: `true` at the end)
    std::fs::write(
        &script,
        "for f in /proc/$$/fd/*; do readlink \"$f\"; done; true\n",
    )
    .unwrap();
    std::fs::set_permissions(&script, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let ran = spawn(script.to_str().unwrap(), &[], None, &[], true, false, NUL).unwrap();
    let out = String::from_utf8(ran.stdout).unwrap();
    let nulls = out.lines().filter(|l| *l == "/dev/null").count();
    // its standard input and its standard error, nothing else
    assert_eq!((ran.exit, nulls), (0, 2), "{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 031 FR149: in a process that has let itself have more files open than it was started with, as `lake` does, a child finds the limit that this one was started with, and all else that a request
/// sets up as without that; so does one that can't start. (A process of its own: this test, run once more by itself. The limit is the whole process's.)
#[test]
fn a_child_of_one_with_many_files_has_the_limit_that_this_one_was_started_with() {
    const APART: &str = "SLEAN_SPAWN_APART";
    if std::env::var_os(APART).is_none() {
        let mut own = std::process::Command::new(std::env::current_exe().unwrap());
        let name = "a_child_of_one_with_many_files_has_the_limit_that_this_one_was_started_with";
        let ran = own
            .args(["--exact", name, "--nocapture"])
            .env(APART, "1")
            .output()
            .unwrap();
        assert!(
            ran.status.success(),
            "{}",
            String::from_utf8_lossy(&ran.stdout)
        );
        return;
    }
    // SAFETY: once, before any Lean object of this process: the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    // SAFETY: a plain C struct, filled in and read.
    let few = unsafe {
        let mut limit: libc::rlimit = std::mem::zeroed();
        assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit), 0);
        limit.rlim_cur = limit.rlim_max.min(777);
        assert_eq!(libc::setrlimit(libc::RLIMIT_NOFILE, &limit), 0);
        limit.rlim_cur
    };
    slean_os::allow_many_open_files();
    assert!(slean_os::start::needs_its_limit_back());
    let ran = |cmd: &str,
               args: &[&str],
               cwd: Option<&str>,
               env: &[(&str, Option<&str>)],
               inherit,
               setsid| {
        let r = spawn(cmd, args, cwd, env, inherit, setsid, NUL).unwrap();
        (r.exit, String::from_utf8(r.stdout).unwrap())
    };
    let script = r#"ulimit -n; pwd; echo "$NEW ${PATH-none}"; echo err >&2; set -- $(cat /proc/$$/stat); [ "$6" = "$1" ] && echo leader; exit 3"#;
    let path = std::env::var("PATH").unwrap();
    let new = [("NEW", Some("new"))];
    assert_eq!(
        ran("sh", &sh(script), Some("/"), &new, true, false),
        (3, format!("{few}\n/\nnew {path}\n"))
    );
    assert_eq!(
        ran("sh", &sh(script), Some("/"), &new, true, true),
        (3, format!("{few}\n/\nnew {path}\nleader\n"))
    );
    let own_path = [("PATH", Some("/usr/bin:/bin"))];
    assert_eq!(
        ran("sh", &sh(script), Some("/"), &own_path, false, false),
        (3, format!("{few}\n/\n /usr/bin:/bin\n"))
    );
    // (every signal has its default action and none is blocked, as in a child of any other process)
    let (exit, said) = ran(
        "sh",
        &sh(r#"grep -E '^Sig(Ign|Blk)' /proc/self/status"#),
        None,
        &[],
        true,
        false,
    );
    let field = |name: &str| {
        let v = said.lines().find_map(|l| l.strip_prefix(name)).unwrap();
        u64::from_str_radix(v.trim(), 16).unwrap()
    };
    assert_eq!((exit, field("SigBlk:")), (0, 0), "{said}");
    assert_eq!(field("SigIgn:") & (1 << (libc::SIGPIPE - 1)), 0, "{said}");
    // (what only the child finds, and what can't start)
    assert_eq!(
        ran("sh", &sh("ulimit -n"), None, &[("PATH", None)], true, false),
        (0, format!("{few}\n"))
    );
    let fails = |cmd, args: &[&str], cwd| spawn(cmd, args, cwd, &[], true, false, NUL).is_err();
    assert!(fails("slean-no-such-program", &[], None));
    assert!(fails("sh", &sh("echo ran"), Some("/nonexistent/slean")));
}
