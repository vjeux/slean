//! What the tests of a build's runs share: each case is a child process, a small build or a run of its own.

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
        it.env("LEAN_BACKTRACE", "0")
            .env_remove("LEAN_ABORT_ON_PANIC");
        // (the C library on Linux fills what is freed: what uses it still doesn't go unseen)
        it.env("MALLOC_PERTURB_", "165");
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

pub fn start() {
    slean_base::panic::install_hook();
    slean_os::allow_many_open_files();
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    slean_rt_core::session::enable();
    slean_rt_core::session::freeze();
    slean_rt_core::task::lean_init_task_manager_using(2);
}
