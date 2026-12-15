//! The resident daemon's client, server and protocol (spec 030 FR11-FR17), with
//! `slean-fake-daemon`'s engine in place of Lean's: routing, relayed output and exit codes,
//! cold fallbacks, one daemon per environment, concurrent starts, stop and idle exit.

use slean_build::daemon::client::{
    ClientContext, LAKE_PART, Route, control, route_lake_with, route_with,
};
use slean_build::daemon::protocol::Request;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

fn tmp(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("slean-daemon-test-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn ctx(dir: &Path, extra: &[(&str, &str)]) -> ClientContext {
    let mut env: Vec<(OsString, OsString)> = vec![
        ("PATH".into(), std::env::var_os("PATH").unwrap_or_default()),
        ("SLEAN_TUNE".into(), "daemon-idle-secs=60".into()),
    ];
    for (k, v) in extra {
        // spec 007's lists: an item joins the variable's items (the last value of a key wins).
        match env.iter_mut().find(|(n, _)| n == k) {
            Some((_, old)) if matches!(*k, "SLEAN_TUNE" | "SLEAN_LOG") => {
                old.push(",");
                old.push(v);
            }
            _ => env.push((k.into(), v.into())),
        }
    }
    ClientContext {
        exe: PathBuf::from(env!("CARGO_BIN_EXE_slean-fake-daemon")),
        env,
        cwd: dir.to_path_buf(),
        dir: dir.join("sockets"),
        enabled_by_env: true,
        daemon_args: vec!["daemon".into()],
        merged: false,
    }
}

fn os(args: &[&str]) -> Vec<OsString> {
    std::iter::once("slean")
        .chain(args.iter().copied())
        .map(OsString::from)
        .collect()
}

/// Routes `args` in `c`; the route and what it printed on stdout and stderr.
fn run(c: &ClientContext, args: &[&str]) -> (Route, String, String) {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let r = route_with(&os(args), c, &mut out, &mut err);
    (
        r,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn daemon_pid(c: &ClientContext) -> u64 {
    let s = control(&c.socket().unwrap(), Request::Status).unwrap();
    s["pid"].as_u64().unwrap()
}

fn stop(c: &ClientContext) {
    let _ = control(&c.socket().unwrap(), Request::Stop);
}

/// spec 030 FR11: a routed check prints what the engine printed, on the same streams, and exits
/// with its code; the second check is served by the same, warm daemon.
#[test]
fn routed_checks_relay_output_and_exit_codes() {
    let d = tmp("relay");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    std::fs::write(d.join("A.lean"), "out hello\nerr warn\nout world\nexit 1\n").unwrap();
    let c = ctx(&d, &[]);
    let (r, out, err) = run(&c, &["A.lean"]);
    assert_eq!(r, Route::Done(1));
    assert_eq!(out, "hello\nworld\n");
    assert_eq!(err, "warn\n");
    let pid = daemon_pid(&c);
    std::fs::write(d.join("B.lean"), "out second\n").unwrap();
    let (r, out, _) = run(&c, &["-Dx=1", "B.lean", "--json"]);
    assert_eq!(r, Route::Done(0));
    assert_eq!(out, "second\n");
    assert_eq!(daemon_pid(&c), pid, "the same daemon serves both checks");
    let s = control(&c.socket().unwrap(), Request::Status).unwrap();
    assert_eq!(s["served"].as_u64(), Some(2));
    // Large outputs go through whole.
    let big: String = (0..20000).map(|i| format!("out line {i}\n")).collect();
    std::fs::write(d.join("C.lean"), &big).unwrap();
    let (r, out, _) = run(&c, &["C.lean"]);
    assert_eq!(r, Route::Done(0));
    assert_eq!(out.lines().count(), 20000);
    assert!(out.ends_with("line 19999\n"));
    stop(&c);
}

/// spec 030 FR11: when the client's stdout and stderr are one file (`2>&1`), what the check wrote
/// to either arrives in the order it was written (Lake's `noRelease` test reads `error: build
/// failed` after the jobs' failures).
#[test]
fn merged_streams_keep_the_order_written() {
    let d = tmp("merged");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    let mut script = String::new();
    let mut expected = String::new();
    for i in 0..300 {
        let side = if i % 3 == 0 { "err" } else { "out" };
        script.push_str(&format!("{side} {side} {i}\n"));
        expected.push_str(&format!("{side} {i}\n"));
    }
    std::fs::write(d.join("A.lean"), script).unwrap();
    let mut c = ctx(&d, &[]);
    c.merged = true;
    // One file behind both streams, as `2>&1` makes it.
    let file = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    struct Shared(std::rc::Rc<std::cell::RefCell<Vec<u8>>>);
    impl std::io::Write for Shared {
        fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
            self.0.borrow_mut().extend_from_slice(b);
            Ok(b.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let (mut out, mut err) = (Shared(file.clone()), Shared(file.clone()));
    let r = route_with(&os(&["A.lean"]), &c, &mut out, &mut err);
    assert_eq!(r, Route::Done(0));
    assert_eq!(String::from_utf8(file.borrow().clone()).unwrap(), expected);
    stop(&c);
}

/// spec 030 FR11, FR13: without `SLEAN_DAEMON` or `--daemon` nothing is routed; `--daemon` is
/// removed from what runs cold; command lines the daemon does not serve, and requests its
/// engine declines, run cold with nothing printed.
#[test]
fn unserved_command_lines_run_cold_with_nothing_printed() {
    let d = tmp("cold");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    std::fs::write(d.join("A.lean"), "out hi\n").unwrap();
    let mut c = ctx(&d, &[]);
    c.enabled_by_env = false;
    assert_eq!(run(&c, &["A.lean"]).0, Route::Cold(os(&["A.lean"])));
    // `--daemon` forces routing.
    assert_eq!(run(&c, &["--daemon", "A.lean"]).0, Route::Done(0));
    c.enabled_by_env = true;
    for args in [
        &["-o", "A.olean", "A.lean"][..],
        &["--stdin"],
        &["--run", "A.lean"],
        &["-Dprofiler=true", "A.lean"],
    ] {
        let (r, out, err) = run(&c, args);
        assert_eq!(r, Route::Cold(os(args)), "{args:?}");
        assert!(out.is_empty() && err.is_empty());
    }
    let (r, _, _) = run(&c, &["--daemon", "-o", "A.olean", "A.lean"]);
    assert_eq!(r, Route::Cold(os(&["-o", "A.olean", "A.lean"])));
    std::fs::write(d.join("U.lean"), "unsupported\n").unwrap();
    let (r, out, err) = run(&c, &["U.lean"]);
    assert_eq!(r, Route::Cold(os(&["U.lean"])));
    assert!(out.is_empty() && err.is_empty());
    stop(&c);
}

/// spec 030 FR13: a daemon that stops before printing anything leaves the check to a cold run;
/// one that stops after printing reports it.
#[test]
fn a_daemon_that_dies_falls_back_or_reports() {
    let d = tmp("crash");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    let c = ctx(&d, &[]);
    std::fs::write(d.join("C.lean"), "crash\n").unwrap();
    let (r, out, err) = run(&c, &["C.lean"]);
    assert_eq!(r, Route::Cold(os(&["C.lean"])));
    assert!(out.is_empty() && err.is_empty());
    // The next check starts a new daemon.
    std::fs::write(d.join("A.lean"), "out back\n").unwrap();
    let (r, out, _) = run(&c, &["A.lean"]);
    assert_eq!((r, out.as_str()), (Route::Done(0), "back\n"));
    std::fs::write(d.join("L.lean"), "out partial\ncrash-late\n").unwrap();
    let (r, out, err) = run(&c, &["L.lean"]);
    assert_eq!(r, Route::Done(1));
    assert_eq!(out, "partial\n");
    assert!(
        err.contains("the daemon stopped during this check"),
        "{err}"
    );
}

/// spec 030 FR14: different environments get different daemons; the same environment shares
/// one, even when clients start it concurrently.
#[test]
fn one_daemon_per_environment_even_when_started_concurrently() {
    let d = tmp("env");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    std::fs::write(d.join("A.lean"), "out a\n").unwrap();
    let pids: Vec<u64> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..6)
            .map(|_| {
                s.spawn(|| {
                    let c = ctx(&d, &[]);
                    let (r, out, _) = run(&c, &["A.lean"]);
                    assert_eq!((r, out.as_str()), (Route::Done(0), "a\n"));
                    daemon_pid(&c)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    assert!(pids.iter().all(|p| *p == pids[0]), "{pids:?}");
    let c = ctx(&d, &[]);
    let other = ctx(&d, &[("CI", "1")]);
    assert_ne!(c.socket().unwrap(), other.socket().unwrap());
    assert_eq!(run(&other, &["A.lean"]).0, Route::Done(0));
    assert_ne!(daemon_pid(&other), daemon_pid(&c));
    // Bookkeeping variables don't make a new daemon.
    let same = ctx(&d, &[("PWD", "/elsewhere"), ("SLEAN_DAEMON", "1")]);
    assert_eq!(same.socket().unwrap(), c.socket().unwrap());
    stop(&c);
    stop(&other);
}

/// spec 030 FR17: a stopped daemon is restarted by the next check; an idle one exits and
/// removes its socket.
#[test]
fn daemons_stop_and_exit_when_idle() {
    let d = tmp("idle");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    std::fs::write(d.join("A.lean"), "out a\n").unwrap();
    let c = ctx(&d, &[]);
    assert_eq!(run(&c, &["A.lean"]).0, Route::Done(0));
    let pid = daemon_pid(&c);
    stop(&c);
    let deadline = Instant::now() + Duration::from_secs(10);
    while c.socket().unwrap().exists() && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(
        !c.socket().unwrap().exists(),
        "a stopped daemon removes its socket"
    );
    assert_eq!(run(&c, &["A.lean"]).0, Route::Done(0));
    assert_ne!(daemon_pid(&c), pid);
    stop(&c);
    let quick = ctx(
        &d,
        &[
            ("SLEAN_TUNE", "daemon-idle-secs=1"),
            ("LEAN_TEST_DAEMON", "quick"),
        ],
    );
    assert_eq!(run(&quick, &["A.lean"]).0, Route::Done(0));
    let socket = quick.socket().unwrap();
    assert!(socket.exists());
    let deadline = Instant::now() + Duration::from_secs(10);
    while socket.exists() && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(50));
    }
    assert!(
        !socket.exists(),
        "an idle daemon exits and removes its socket"
    );
}

/// spec 030 FR11: requests run in the client's working directory, with its options.
#[test]
fn checks_run_in_the_clients_directory() {
    let d = tmp("cwd");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    let sub = d.join("sub");
    std::fs::create_dir_all(&sub).unwrap();
    std::fs::write(sub.join("A.lean"), "out in sub\n").unwrap();
    let mut c = ctx(&d, &[]);
    c.cwd = sub.clone();
    let mut log = d.join("log.jsonl").into_os_string();
    let mut daemon_log = OsString::from("daemon=");
    daemon_log.push(&log);
    c.env.push(("SLEAN_LOG".into(), daemon_log));
    // The log is not part of the key (a `daemon-*` item of SLEAN_LOG, spec 007).
    let (r, out, _) = run(&c, &["A.lean", "-Dpp.all=true"]);
    assert_eq!((r, out.as_str()), (Route::Done(0), "in sub\n"));
    log.push("");
    let line = std::fs::read_to_string(&log).unwrap();
    let v: serde_json::Value = serde_json::from_str(line.lines().next().unwrap()).unwrap();
    assert_eq!(v["code"], 0);
    assert_eq!(v["stats"]["cwd"], sub.display().to_string());
    assert_eq!(v["stats"]["opts"][0], "Dpp.all=true");
    stop(&c);
}

/// spec 030 FR15: when a module file a check read changes (a rebuilt import), the daemon hands
/// the next check to a new daemon, which serves it; the client sees only the check's output.
#[test]
fn a_changed_module_file_restarts_the_daemon() {
    let d = tmp("restart");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    std::fs::write(d.join("M.olean"), "v1").unwrap();
    std::fs::write(d.join("A.lean"), "read M.olean\nout checked\n").unwrap();
    let c = ctx(&d, &[]);
    let (r, out, _) = run(&c, &["A.lean"]);
    assert_eq!((r, out.as_str()), (Route::Done(0), "checked\n"));
    let pid = daemon_pid(&c);
    // Unchanged: the same daemon.
    assert_eq!(run(&c, &["A.lean"]).0, Route::Done(0));
    assert_eq!(daemon_pid(&c), pid);
    // Rebuilt the way Lean writes module files: a new file renamed over the old one.
    std::fs::write(d.join("M.olean.tmp"), "v2").unwrap();
    std::fs::rename(d.join("M.olean.tmp"), d.join("M.olean")).unwrap();
    let (r, out, err) = run(&c, &["A.lean"]);
    assert_eq!(
        (r, out.as_str(), err.as_str()),
        (Route::Done(0), "checked\n", "")
    );
    let new_pid = daemon_pid(&c);
    assert_ne!(new_pid, pid, "a new daemon serves after the change");
    // A file removed counts too.
    std::fs::remove_file(d.join("M.olean")).unwrap();
    std::fs::write(d.join("B.lean"), "out other\n").unwrap();
    let (r, out, _) = run(&c, &["B.lean"]);
    assert_eq!((r, out.as_str()), (Route::Done(0), "other\n"));
    assert_ne!(daemon_pid(&c), new_pid);
    stop(&c);
}

/// spec 030 FR17: a daemon over its memory budget (`SLEAN_TUNE=daemon-max-rss-mb`) leaves the
/// next check to a new daemon; a daemon whose binary was rebuilt exits (no client reaches it).
#[test]
fn daemons_exit_over_budget_or_when_their_binary_changes() {
    let d = tmp("budget");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    std::fs::write(d.join("A.lean"), "out a\n").unwrap();
    let c = ctx(&d, &[("SLEAN_TUNE", "daemon-max-rss-mb=1")]);
    let (r, out, _) = run(&c, &["A.lean"]);
    assert_eq!((r, out.as_str()), (Route::Done(0), "a\n"));
    let deadline = Instant::now() + Duration::from_secs(10);
    while c.socket().unwrap().exists() && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(
        !c.socket().unwrap().exists(),
        "over budget, the daemon exits"
    );
    assert_eq!(run(&c, &["A.lean"]).0, Route::Done(0));
    // An engine that holds memory it cannot free asks for a new process the same way.
    let e = ctx(&d, &[("LEAN_TEST_DAEMON", "engine")]);
    std::fs::write(d.join("E.lean"), "exit-after\nout e\n").unwrap();
    assert_eq!(
        run(&e, &["E.lean"]),
        (Route::Done(0), "e\n".into(), String::new())
    );
    let deadline = Instant::now() + Duration::from_secs(10);
    while e.socket().unwrap().exists() && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(!e.socket().unwrap().exists(), "the engine asked to exit");
    assert_eq!(run(&e, &["A.lean"]).0, Route::Done(0));
    // A copy of the daemon's binary, rebuilt while it runs.
    let exe = d.join("fake-daemon");
    std::fs::copy(env!("CARGO_BIN_EXE_slean-fake-daemon"), &exe).unwrap();
    let mut c = ctx(&d, &[("LEAN_TEST_DAEMON", "copy")]);
    c.exe = exe.clone();
    // Executing a file just written can fail while another test's child, forked before the
    // copy was closed, still holds it open for writing (ETXTBSY): try again.
    let mut routed = false;
    for _ in 0..20 {
        if run(&c, &["A.lean"]).0 == Route::Done(0) {
            routed = true;
            break;
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    assert!(routed);
    let socket = c.socket().unwrap();
    assert!(socket.exists());
    let tmp_exe = d.join("fake-daemon.new");
    std::fs::copy(env!("CARGO_BIN_EXE_slean-fake-daemon"), &tmp_exe).unwrap();
    std::fs::rename(&tmp_exe, &exe).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    while socket.exists() && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(50));
    }
    assert!(!socket.exists(), "a daemon whose binary changed exits");
}

/// spec 030 FR14, FR17: files importing different modules are served by different daemons (a
/// process runs an import's initializers once, and an extension an import registers is unknown to
/// the environments imported before it); files with the same imports, or only the prelude, share
/// one; `--stop` reaches them all; past `daemon-max` daemons, starting one stops the least
/// recently used.
#[test]
fn one_daemon_per_import_set() {
    let d = tmp("imports");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    for (f, text) in [
        ("A.lean", "import Foo\nout a\n"),
        ("A2.lean", "import Foo\n\nout a2\n"),
        ("B.lean", "import Bar\nout b\n"),
        ("P.lean", "out p\n"),
        ("C.lean", "import Baz\nout c\n"),
    ] {
        std::fs::write(d.join(f), text).unwrap();
    }
    let log = d.join("log").display().to_string();
    let daemon_log = format!("daemon={log}");
    let c = ctx(
        &d,
        &[("SLEAN_TUNE", "daemon-max=3"), ("SLEAN_LOG", &daemon_log)],
    );
    let pid_of = |c: &ClientContext, f: &str| -> u64 {
        let (r, _, _) = run(c, &[f]);
        assert_eq!(r, Route::Done(0));
        let log = std::fs::read_to_string(d.join("log")).unwrap();
        let last: serde_json::Value = serde_json::from_str(log.lines().last().unwrap()).unwrap();
        last["stats"]["pid"].as_u64().unwrap()
    };
    let a = pid_of(&c, "A.lean");
    assert_eq!(
        pid_of(&c, "A2.lean"),
        a,
        "the same imports, the same daemon"
    );
    let b = pid_of(&c, "B.lean");
    assert_ne!(b, a);
    let p = pid_of(&c, "P.lean");
    assert!(p != a && p != b);
    assert_eq!(
        daemon_pid(&c),
        p,
        "the prelude's daemon has the first socket"
    );
    assert_eq!(c.sockets().unwrap().len(), 3);
    // A fourth import set: the least recently used daemon (A's) makes room.
    std::thread::sleep(Duration::from_millis(20));
    let _ = pid_of(&c, "B.lean");
    let _ = pid_of(&c, "P.lean");
    let cc = pid_of(&c, "C.lean");
    assert!(![a, b, p].contains(&cc));
    let deadline = Instant::now() + Duration::from_secs(10);
    while c.sockets().unwrap().len() > 3 && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(20));
    }
    assert_eq!(c.sockets().unwrap().len(), 3);
    assert_ne!(pid_of(&c, "A.lean"), a, "A's daemon was stopped");
    for s in c.sockets().unwrap() {
        let _ = control(&s, Request::Stop);
    }
}

/// spec 011 FR8, spec 030 FR14: a daemon reads import images but never writes them
/// (`SLEAN_IMAGES=load`), unless the client set `SLEAN_IMAGES` itself.
#[test]
fn daemons_read_images_without_writing_them() {
    let d = tmp("images");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    std::fs::write(d.join("A.lean"), "out a\n").unwrap();
    let log = d.join("log").display().to_string();
    let daemon_log = format!("daemon={log}");
    let images = |extra: &[(&str, &str)]| -> serde_json::Value {
        let mut vars = vec![("SLEAN_LOG", daemon_log.as_str())];
        vars.extend_from_slice(extra);
        let c = ctx(&d, &vars);
        assert_eq!(run(&c, &["A.lean"]).0, Route::Done(0));
        stop(&c);
        let text = std::fs::read_to_string(&log).unwrap();
        let last: serde_json::Value = serde_json::from_str(text.lines().last().unwrap()).unwrap();
        last["stats"]["images"].clone()
    };
    assert_eq!(images(&[]), "load");
    assert_eq!(images(&[("SLEAN_IMAGES", "0")]), "0");
}

/// spec 030 FR19: `lake`'s command lines go to a daemon of their own beside `slean`'s (the socket
/// part `lake`), started with `--slean-daemon`, which takes them unparsed; the client relays the
/// output and the exit code, and a command line the daemon declines runs cold, nothing printed.
#[test]
fn lake_command_lines_reach_a_lake_daemon() {
    let d = tmp("lake");
    std::fs::create_dir_all(d.join("sockets")).unwrap();
    let mut c = ctx(&d, &[]);
    c.daemon_args = vec!["--slean-daemon".into()];
    let lake = |args: &[&str]| {
        let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let code = route_lake_with(&args, &c, &mut out, &mut err);
        (
            code,
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        )
    };
    assert_eq!(
        lake(&["build", "Foo"]),
        (Some(0), "lake build Foo\n".into(), "".into())
    );
    assert_eq!(
        lake(&["build", "exit=3"]),
        (Some(3), "lake build exit=3\n".into(), "".into())
    );
    assert_eq!(
        lake(&["build", "unsupported"]),
        (None, "".into(), "".into())
    );
    let socket = c.socket_for(LAKE_PART).unwrap();
    assert!(socket.exists());
    // `slean`'s daemon for the same binary and environment is another process, not started.
    assert!(!c.socket().unwrap().exists());
    let status = control(&socket, Request::Status).unwrap();
    assert_eq!(status["engine"]["checks"], 3, "{status}");
    let _ = control(&socket, Request::Stop);
}
