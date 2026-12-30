//! What a session has open is let go of when it ends, as a process's end lets go of it (spec 044
//! FR46). The test runs itself as a child for each way of ending.
#![cfg(all(feature = "abi", unix))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::frame::Owned;
use slean_rt_core::io::*;
use slean_rt_core::lean::*;
use slean_rt_core::session::Session;
use slean_rt_core::stop::run_apart;
use slean_rt_core::uv::tcp::*;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// The value of an owned `IO` result, owned.
fn value(r: *mut lean_object) -> *mut lean_object {
    // SAFETY: an owned result that holds a value, which gets a reference of its own.
    unsafe {
        assert!(lean_io_result_is_ok(r));
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        v
    }
}

fn text(s: &str) -> *mut lean_object {
    Owned::string(s.as_bytes()).into_raw()
}

/// Opens `path` for writing, as `IO.FS.Handle.mk path .write` does: the handle, which nobody frees.
fn write_to(path: &Path) -> *mut lean_object {
    // SAFETY: a borrowed string and a mode.
    value(unsafe { lean_io_prim_handle_mk(text(path.to_str().unwrap()), 1) })
}

/// Writes `s` to the handle `h`, which buffers it.
fn put(h: *mut lean_object, s: &str) {
    // SAFETY: borrowed objects.
    value(unsafe { lean_io_prim_handle_put_str(h, text(s)) });
}

/// `127.0.0.1:0`, a Lean `SocketAddress`.
fn loopback() -> *mut lean_object {
    // SAFETY: `pton`'s owned `Option IPv4Addr`, its address moved into a fresh `SocketAddressV4`
    // (one object field and the port), held by a fresh `SocketAddress.v4`.
    unsafe {
        let some = slean_rt_core::uv::net_addr::lean_uv_pton_v4(text("127.0.0.1"));
        let ip = lean_ctor_get(some, 0);
        lean_inc(ip);
        let v4 = lean_alloc_ctor(0, 1, 2);
        lean_ctor_set(v4, 0, ip);
        lean_ctor_set_uint16(v4, 8, 0);
        let a = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(a, 0, v4);
        a
    }
}

/// `f` holds within 20 seconds.
fn soon(f: impl Fn() -> bool) -> bool {
    let until = Instant::now() + Duration::from_secs(20);
    while !f() {
        if Instant::now() > until {
            return false;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    true
}

/// Runs this test binary's test `test` as a child on `case`, which ends well.
fn child(test: &str, case: &str) {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env("SLEAN_OPEN_CASE", case)
        // (the C library fills what is freed: what uses it still doesn't go unseen)
        .env("MALLOC_PERTURB_", "165")
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && text.contains("all well"),
        "{case}: {text}{err}"
    );
}

/// The case this process is to run, when it is a child.
fn case() -> Option<String> {
    std::env::var("SLEAN_OPEN_CASE").ok()
}

/// Sets up a process that runs sessions; a directory of its own for the case `how`.
fn start(how: &str) -> PathBuf {
    slean_base::panic::install_hook();
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    slean_rt_core::session::enable();
    slean_rt_core::session::freeze();
    slean_rt_core::task::lean_init_task_manager_using(2);
    let dir = std::env::temp_dir().join(format!("slean-open-{how}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    dir
}

fn end(dir: &Path) -> ! {
    std::fs::remove_dir_all(dir).unwrap();
    println!("all well");
    slean_rt_core::ending::process_exit(0)
}

/// Starts `sh -c script`, its input a pipe: the `IO.Process.Child`, which nobody frees.
fn shell(script: &str) -> *mut lean_object {
    // `{ cmd := "sh", args, stdin := .piped }`
    let args = Owned::array(vec![Owned::string(b"-c"), Owned::string(script.as_bytes())]);
    let fields = vec![
        Owned::ctor(0, vec![], &[0, 1, 1]),
        Owned::string(b"sh"),
        args,
        Owned::boxed(0),
        Owned::array(vec![]),
    ];
    let args = Owned::ctor(0, fields, &[1, 0]).into_raw();
    // SAFETY: an owned `SpawnArgs`.
    value(unsafe { slean_rt_core::process::lean_io_process_spawn(args) })
}

/// spec 044 FR46: a file a session locked is free for another once it ended, a program that reads its
/// input from a pipe of the session's sees its end, a socket it listened at refuses connections
/// and one it had is closed: whether the run returned, exited, or was stopped by an abort or an
/// internal panic, with the objects never freed. What it had written to a file is there, except
/// after an abort (but on macOS, whose `abort` writes it). What the process opened itself stays open.
#[test]
fn a_session_lets_go_of_what_it_has_open_when_it_ends() {
    let test = "a_session_lets_go_of_what_it_has_open_when_it_ends";
    let Some(how) = case() else {
        for how in ["returns", "exits", "aborts", "panics"] {
            child(test, how);
        }
        return;
    };
    let dir = start(&how);
    let file = |name: &str| -> PathBuf { dir.join(name) };
    // the process's own
    let own = write_to(&file("own")) as usize;
    let (locked, done, how_it_ends) = (file("locked"), file("done"), how.clone());
    // (a port nobody had a moment ago)
    let (tx, port) = std::sync::mpsc::channel::<u16>();
    let (connected_tx, connected) = std::sync::mpsc::channel::<()>();
    let s = Session::new();
    let client = std::thread::spawn(move || {
        let port = port.recv().unwrap();
        let mut c = std::net::TcpStream::connect(("127.0.0.1", port)).unwrap();
        connected_tx.send(()).unwrap();
        c.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
        // the end of the stream, or a reset: no timeout
        let end = c.read(&mut [0u8; 8]);
        let closed = !matches!(&end, Err(e) if e.kind() == std::io::ErrorKind::WouldBlock);
        (port, closed)
    });
    let r = run_apart(&s, move || {
        let h = write_to(&locked);
        // SAFETY: a borrowed handle.
        value(unsafe { lean_io_prim_handle_lock(h, 1) });
        put(h, "written");
        shell(&format!("cat > /dev/null; echo ended > {}", done.display()));
        // SAFETY: owned and borrowed objects as each function takes them; the results are kept.
        unsafe {
            let server = value(lean_uv_tcp_new());
            value(lean_uv_tcp_bind(server, loopback()));
            value(lean_uv_tcp_listen(server, 16));
            let name = value(lean_uv_tcp_getsockname(server));
            tx.send(lean_ctor_get_uint16(lean_ctor_get(name, 0), 8))
                .unwrap();
        }
        connected.recv().unwrap();
        // (the loop's thread accepts it)
        std::thread::sleep(Duration::from_millis(100));
        match how_it_ends.as_str() {
            "returns" => {}
            "exits" => {
                // (ends the session, and returns an error)
                lean_io_exit(0);
            }
            "aborts" => slean_base::panic::abort(),
            _ => slean_rt_core::object::internal_panic(b"boom"),
        }
    });
    println!("{how}: {r:?}");
    let (port, closed) = client.join().unwrap();
    assert!(closed, "the connection is still open");
    assert!(std::net::TcpStream::connect(("127.0.0.1", port)).is_err());
    assert!(soon(|| file("done").exists()), "the program still waits");
    let locked = file("locked");
    let kept = std::fs::read_to_string(&locked).unwrap();
    let is_kept = how != "aborts" || slean_os::ABORT_WRITES_STREAMS;
    assert_eq!(kept, if is_kept { "written" } else { "" });
    let next = std::thread::spawn(move || {
        run_apart(&Session::new(), move || {
            let h = write_to(&locked);
            // SAFETY: a borrowed handle.
            value(unsafe { lean_io_prim_handle_lock(h, 1) });
        })
    });
    assert!(soon(|| next.is_finished()), "the file is still locked");
    next.join().unwrap().unwrap().unwrap();
    // SAFETY: the handle opened above, freed here.
    unsafe {
        put(own as *mut lean_object, "open");
        lean_dec(own as *mut lean_object);
    }
    assert_eq!(std::fs::read_to_string(file("own")).unwrap(), "open");
    end(&dir);
}

/// spec 044 FR46: sessions that end while another of their threads closes the files they have open, with
/// text still buffered: each stream is written by one of the two, and is not when it is closed. 16
/// at a time, 40 files each, the run's end anywhere in the closing of them.
#[test]
fn a_session_ends_while_a_thread_closes_its_files() {
    let test = "a_session_ends_while_a_thread_closes_its_files";
    if case().is_none() {
        child(test, "closing");
        return;
    }
    let dir = start("closing");
    let sessions = |w: usize| {
        for round in 0..400 {
            let paths: Vec<PathBuf> = (0..40).map(|i| dir.join(format!("{w}-{i}"))).collect();
            let (closes, closer) = std::sync::mpsc::channel();
            let r = run_apart(&Session::new(), move || {
                let handles: Vec<usize> = paths
                    .iter()
                    .map(|p| {
                        let h = write_to(p);
                        put(h, "some text");
                        h as usize
                    })
                    .collect();
                let (go, went) = std::sync::mpsc::channel();
                let thread = std::thread::spawn(move || {
                    for (i, h) in handles.into_iter().enumerate() {
                        if i == 2 {
                            go.send(()).unwrap();
                        }
                        // SAFETY: the handle opened above, which nobody else has.
                        unsafe { lean_dec(h as *mut lean_object) };
                    }
                });
                closes.send(thread).unwrap();
                went.recv().unwrap();
                for _ in 0..(round % 200) {
                    std::hint::spin_loop();
                }
            });
            r.unwrap().unwrap();
            closer.recv().unwrap().join().unwrap();
        }
    };
    std::thread::scope(|s| {
        for w in 0..16 {
            let sessions = &sessions;
            s.spawn(move || sessions(w));
        }
    });
    end(&dir);
}

/// spec 044 FR46: a session that ends with text buffered for a program that reads it late ends once it is
/// written, as its process would, and holds nobody else up meanwhile, though that takes longer
/// than the wait FR42 ends the process for: neither another session's opening and closing of
/// files, nor the end of one that is stopped. It is freed then, though its handles never are.
#[test]
fn a_program_that_reads_late_holds_up_only_its_session() {
    let test = "a_program_that_reads_late_holds_up_only_its_session";
    if case().is_none() {
        child(test, "late");
        return;
    }
    let dir = start("late");
    let got = dir.join("got");
    let script = format!("sleep 12; cat > {}", got.display());
    let session = Session::new();
    let kept = Arc::downgrade(&session);
    let late = std::thread::spawn(move || {
        run_apart(&session, move || {
            let child = shell(&script);
            // SAFETY: the child's first field, its input's handle.
            let input = unsafe { lean_ctor_get(child, 0) };
            // what the pipe holds, then a few bytes more
            for _ in 0..16 {
                put(input, &"x".repeat(4096));
            }
            // SAFETY: a borrowed handle.
            value(unsafe { lean_io_prim_handle_flush(input) });
            put(input, "the last words");
        })
    });
    std::thread::sleep(Duration::from_millis(500));
    let stopped = run_apart(&Session::new(), || slean_base::panic::abort());
    assert!(stopped.unwrap().is_err());
    let file = dir.join("file");
    let longest = run_apart(&Session::new(), move || {
        let mut longest = Duration::ZERO;
        let until = Instant::now() + Duration::from_secs(10);
        while Instant::now() < until {
            let start = Instant::now();
            let h = write_to(&file);
            put(h, "x");
            // SAFETY: the handle opened above, freed here.
            unsafe { lean_dec(h) };
            longest = longest.max(start.elapsed());
            std::thread::sleep(Duration::from_millis(2));
        }
        longest
    });
    let longest = longest.unwrap().unwrap();
    assert!(!late.is_finished(), "the program read early");
    assert!(longest < Duration::from_secs(2), "{longest:?} for one file");
    late.join().unwrap().unwrap().unwrap();
    assert!(soon(|| kept.upgrade().is_none()), "the session is kept");
    let all = (16 * 4096 + "the last words".len()) as u64;
    assert!(soon(
        || std::fs::metadata(&got).is_ok_and(|m| m.len() == all)
    ));
    end(&dir);
}
