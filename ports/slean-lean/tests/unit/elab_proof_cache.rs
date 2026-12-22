//! The proof-term cache's per-run state (spec 017 FR48) in a process of sessions (spec 044 FR3).

use lean_obj::session::Session;
use slean_lean::elab::proof_cache::{set_writes_module, writes_module};

/// spec 017 FR48, spec 044 FR3: whether a run writes its module's file (`-o`) is the run's own:
/// in a process of sessions, one run's `-o` decided where another run's stored entries went.
#[test]
fn whether_a_run_writes_its_module_is_its_sessions_own() {
    let (a, b) = (Session::new(), Session::new());
    a.run(|| set_writes_module(true)).ok().expect("a session");
    b.run(|| set_writes_module(false)).ok().expect("a session");
    assert!(a.run(writes_module).ok().expect("a session"));
    assert!(!b.run(writes_module).ok().expect("a session"));
}
