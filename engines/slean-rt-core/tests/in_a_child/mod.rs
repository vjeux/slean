//! What the tests of a build's runs share: each case is a child process, a small build or a run of its own.

use slean_rt_core::frame::Owned;
use slean_rt_core::io::lean_io_prim_handle_mk;
use slean_rt_core::lean::{self, lean_object};
use std::path::Path;

/// Runs this binary's test `test` as a child on `case`, with the variable a build starts it with, if
/// it does: what it printed, then how it ended.
pub fn child(test: &str, case: &str, variable: Option<(&str, String)>) -> String {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env("SLEAN_RUNS_CASE", case)
        .envs(variable)
        .output()
        .unwrap();
    format!(
        "{}{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        out.status
    )
}

pub fn case() -> Option<String> {
    std::env::var("SLEAN_RUNS_CASE").ok()
}

pub fn start() {
    slean_base::panic::install_hook();
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    slean_rt_core::session::enable();
    slean_rt_core::session::freeze();
    slean_rt_core::task::lean_init_task_manager_using(2);
}

/// `f` applied to the path `path`, a Lean string: its `IO` result, which holds a value.
pub fn on(path: &[u8], f: impl FnOnce(*mut lean_object) -> *mut lean_object) -> Owned {
    let path = Owned::string(path).into_raw();
    // SAFETY: a string this owns, lent to `f` and released; `f`'s result is owned.
    let r = unsafe {
        let r = Owned::from_raw(f(path));
        lean::lean_dec(path);
        r
    };
    assert_eq!(r.borrow().ctor_tag(), Some(0));
    r
}

/// Opens `path` for writing, as `IO.FS.Handle.mk path .write` does.
pub fn write_to(path: &Path) {
    // SAFETY: a borrowed string and a mode.
    on(path.to_str().unwrap().as_bytes(), |p| unsafe {
        lean_io_prim_handle_mk(p, 1)
    });
}
