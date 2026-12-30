//! What the tests of a build's runs share: each case is a child process, a small build or a run of its own.

use slean_rt_core::frame::Owned;
use slean_rt_core::io::lean_io_prim_handle_mk;
use slean_rt_core::lean::{self, lean_object};
use std::path::Path;

/// The variable that says which case a child is to run.
pub const CASE: &str = "SLEAN_RUNS_CASE";

/// The command line that runs the test `test` alone.
pub fn alone(test: &str) -> [&str; 4] {
    ["--exact", test, "--nocapture", "--test-threads=1"]
}

/// Runs this binary's test `test` as a child on `case`: what it printed, then how it ended. On Windows this is its starter, as `lake.exe` is `lean.exe`'s: what each next one printed follows.
pub fn child(test: &str, case: &str) -> String {
    let starter = slean_os::next::Starter::new().unwrap();
    let mut all = String::new();
    let mut more = None;
    loop {
        let mut it = std::process::Command::new(std::env::current_exe().unwrap());
        it.args(alone(test)).env(CASE, case).envs(more.take());
        if cfg!(windows) {
            it.env(slean_os::next::VARIABLE, starter.name());
        }
        let out = it.output().unwrap();
        for text in [&out.stdout, &out.stderr] {
            all += &String::from_utf8_lossy(text);
        }
        more = starter.wants_a_next_one();
        if more.is_none() {
            return format!("{all}\n{}", out.status);
        }
    }
}

pub fn case() -> Option<String> {
    std::env::var(CASE).ok()
}

/// Starts `program` with `args` and the variables `env`, its standard streams as `streams` say (0 a pipe, 1 this process's, 2 `/dev/null`), by `IO.Process.spawn`: the `IO.Process.Child`, never freed.
pub fn spawn(program: &str, args: &[&str], env: &[(&str, &str)], streams: [u8; 3]) -> usize {
    let text = |s: &str| Owned::string(s.as_bytes());
    let args = args.iter().map(|a| text(a)).collect();
    let env = env.iter().map(|(name, value)| {
        let value = Owned::some(text(value));
        Owned::ctor(0, vec![text(name), value], &[])
    });
    let fields = vec![
        Owned::ctor(0, vec![], &streams),
        text(program),
        Owned::array(args),
        Owned::boxed(0),
        Owned::array(env.collect()),
    ];
    let args = Owned::ctor(0, fields, &[1, 0]).into_raw();
    // SAFETY: an owned `SpawnArgs`; the result holds the child, which gets a reference of its own.
    unsafe {
        let r = slean_rt_core::process::lean_io_process_spawn(args);
        assert!(lean::lean_io_result_is_ok(r));
        let child = lean::lean_io_result_get_value(r);
        lean::lean_inc(child);
        lean::lean_dec(r);
        child as usize
    }
}

/// Waits for the program `child` ([`spawn`]): its exit code.
pub fn wait_for(child: usize) -> u32 {
    // SAFETY: a configuration nobody reads and the child, borrowed.
    unsafe {
        let r = slean_rt_core::process::lean_io_process_child_wait(
            lean::lean_box(0),
            child as *mut lean_object,
        );
        lean::lean_unbox_uint32(lean::lean_io_result_get_value(r))
    }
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
