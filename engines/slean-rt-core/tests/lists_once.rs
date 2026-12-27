//! What a process has `SLEAN_LOG`, `SLEAN_TUNE` and `SLEAN_DEBUG` set to is read once (spec 007 FR13). A binary of its own, whose child has them
//! from its start, and changes its environment. Its memory comes from slean-rt-core's heap, as in slean's programs: that asks for numbers of its
//! own while a list is read.

use slean_base::env::{LogTarget, debug, log, tune};
use slean_rt_core::alloc::RustAlloc;

#[global_allocator]
static HEAP: RustAlloc = RustAlloc;

/// Set in the process that this test starts.
const CHILD: &str = "SLEAN_LISTS_ONCE_CHILD";

/// spec 007 FR13: each list says the same to everybody, however many ask first, and says it still when the environment has something else.
#[test]
fn a_list_is_read_once() {
    if std::env::var_os(CHILD).is_some() {
        return as_the_child();
    }
    let mut child = std::process::Command::new(std::env::current_exe().unwrap());
    child.args(["a_list_is_read_once", "--exact", "--nocapture"]);
    child.env(CHILD, "1").env("SLEAN_LOG", "jit");
    child.env(
        "SLEAN_TUNE",
        "jit-threshold=7,purge-delay-ms=300,burst-mib=3,pool-reserve-mib=5",
    );
    let out = child.env("SLEAN_DEBUG", "recheck").output().unwrap();
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{}: {said}", out.status);
}

fn as_the_child() {
    let says = || {
        let numbers = [tune("jit-threshold"), tune::<u32>("purge-delay-ms")];
        (log("jit"), log("cdn"), numbers, debug("recheck"))
    };
    let first: Vec<_> = std::thread::scope(|s| {
        let asked: Vec<_> = (0..16).map(|_| s.spawn(says)).collect();
        asked.into_iter().map(|a| a.join().unwrap()).collect()
    });
    let right = (Some(LogTarget::Stderr), None, [Some(7), Some(300)], true);
    assert!(first.iter().all(|f| *f == right), "{first:?}");
    // SAFETY: nobody reads the environment meanwhile: this process runs one test, and its threads are over
    unsafe {
        std::env::remove_var("SLEAN_LOG");
        std::env::set_var("SLEAN_TUNE", "jit-threshold=8");
        std::env::remove_var("SLEAN_DEBUG");
    }
    assert_eq!(says(), right);
}
