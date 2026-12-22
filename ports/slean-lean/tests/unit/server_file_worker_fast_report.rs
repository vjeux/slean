//! The file worker's fast report (spec 031 FR99) in a process of sessions (spec 044 FR3).

use lean_obj::session::{Ended, Session};
use slean_lean::server::server::file_worker::fast_report::{begin, on, turn_off};
use std::sync::Arc;

fn within(s: &Arc<Session>, f: impl FnOnce()) {
    match s.run(f) {
        Ok(()) => {}
        Err(Ended::Panic(m)) => panic!("{m}"),
        Err(Ended::Exit(c)) => panic!("exit {c}"),
        Err(Ended::Stopped(how)) => panic!("exit {}", how.code()),
        Err(Ended::Left) => unreachable!("nothing runs it elsewhere"),
    }
}

/// spec 031 FR99, spec 044 FR3: each file worker's fast path is its own: a worker's first change
/// turns recording on for it alone, and one worker's fast path turned off leaves the other's on
/// (the language server's workers are sessions of one session server, and one file's kept version
/// decided another file's fast reports).
#[test]
fn each_file_worker_has_its_own_fast_path() {
    let (a, b) = (Session::new(), Session::new());
    within(&a, || {
        assert!(!on());
        begin();
        assert!(on());
    });
    within(&b, || {
        assert!(!on(), "another worker's change turned it on")
    });
    within(&a, || turn_off("a test".into()));
    within(&b, || {
        begin();
        assert!(on(), "another worker's fast path turned off this one's");
    });
    within(&a, || assert!(!on()));
}
