//! Unit tests of `slean_lean::data::names`.

use lean_obj::Value as _;
use slean_lean::data::names::{name, name_dotted};

/// spec 010 FR24: the names a thread's caches keep are released when the thread ends its Lean
/// code (`lean_finalize_thread`), and the caches fill again after it.
#[test]
fn a_threads_name_caches_go_at_its_end() {
    std::thread::spawn(|| {
        let a = name(&["SleanTest", "ThreadEnd"]);
        let b = name_dotted("SleanTest.Dotted");
        assert!(!a.as_obj().is_exclusive() && !b.as_obj().is_exclusive());
        slean_rt::init::run_thread_finalizers();
        assert!(a.as_obj().is_exclusive() && b.as_obj().is_exclusive());
        let c = name(&["SleanTest", "ThreadEnd"]);
        assert!(!c.as_obj().is_exclusive());
        slean_rt::init::run_thread_finalizers();
        assert!(c.as_obj().is_exclusive());
    })
    .join()
    .expect("the test thread");
}
