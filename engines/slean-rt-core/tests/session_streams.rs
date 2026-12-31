//! A session's captured standard streams are its own, as a process's are (spec 044 FR7): this
//! binary links slean-rt-core and prints through the runtime's own `IO.eprintln`.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

mod in_a_child;
#[path = "in_a_child/print.rs"]
mod print;
#[path = "in_a_child/program.rs"]
mod program;
#[path = "in_a_child/spawn.rs"]
mod spawn;

use slean_rt_core::frame::Owned;
use slean_rt_core::session::Session;
use std::io::{Read as _, Seek as _, Write as _};
use std::time::Duration;

/// spec 044 FR7: what a session prints on its standard error (`dbg_trace`, `IO.eprintln`) reaches
/// the file it captured at once, with nothing flushed: the language server's tests read a
/// worker's `dbg_trace` before the diagnostics it publishes next, as from stock Lean's worker.
#[test]
fn a_session_s_standard_error_is_unbuffered() {
    // SAFETY: once per process (idempotent): the runtime's handle class and default streams.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let (mut read, write) = std::io::pipe().unwrap();
    let s = Session::new();
    s.capture(2, write).unwrap();
    assert_eq!(
        s.run(|| slean_rt_core::io::eprintln(Owned::string(b"blocked!"))),
        Ok(())
    );
    let (says, said) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut got = [0u8; 64];
        let n = read.read(&mut got).unwrap();
        says.send(got[..n].to_vec())
    });
    let got = said.recv_timeout(Duration::from_secs(20));
    assert_eq!(got.unwrap(), b"blocked!\n");
}

/// spec 044 FR7: a program that a session starts, and that's to have the streams of whoever starts it, has the session's: it reads the session's input, and what it prints comes where the session's own output goes,
/// in the order in which it was written.
#[test]
fn a_program_of_a_session_has_the_session_s_streams() {
    let test = "a_program_of_a_session_has_the_session_s_streams";
    program::is_one();
    if in_a_child::case().is_none() {
        let out = in_a_child::child(test, "program");
        assert!(out.ends_with(": 0") && out.contains("all well"), "{out}");
        return;
    }
    in_a_child::start();
    let dir = std::env::temp_dir().join(format!("slean-streams-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let file = |name: &str| {
        let how = &mut std::fs::File::options();
        let how = how.read(true).write(true).create_new(true);
        how.open(dir.join(name)).unwrap()
    };
    let files = ["in", "out", "err"].map(file);
    let session = Session::new();
    for (i, f) in files.iter().enumerate() {
        session.capture(i, f.try_clone().unwrap()).unwrap();
    }
    let [mut input, mut out, mut err] = files;
    input.write_all(b"the session's input").unwrap();
    input.rewind().unwrap();
    let done = dir.join("done");
    let ends = format!("write {}", done.display());
    let r = session.run(move || {
        print::print("before");
        program::start(test, &["out", "says here", "warns there", &ends], [1; 3]);
        let until = std::time::Instant::now() + Duration::from_secs(20);
        while !done.exists() {
            assert!(std::time::Instant::now() < until, "it isn't done");
            std::thread::sleep(Duration::from_millis(5));
        }
        print::print("after");
    });
    assert_eq!(r, Ok(()));
    session.flush_streams();
    let text = |f: &mut std::fs::File| {
        let mut all = String::new();
        f.rewind().unwrap();
        f.read_to_string(&mut all).unwrap();
        all
    };
    // (libtest says something first)
    let said = text(&mut out);
    assert!(said.starts_with("before"), "{said}");
    assert!(said.ends_with("the session's inputhereafter"), "{said}");
    let warned = text(&mut err);
    assert!(warned.ends_with("there"), "{warned}");
    drop((input, out, err, session));
    std::fs::remove_dir_all(&dir).unwrap();
    println!("all well");
    slean_rt_core::ending::process_exit(0)
}
