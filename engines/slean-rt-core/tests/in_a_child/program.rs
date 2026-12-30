//! Programs that a test's child starts, on each system alike: they're the test's own binary, which does what it's told.

use super::in_a_child::{alone, spawn};
use std::path::Path;

/// The variable that makes a test's process a program that does what's said there.
const DOES: &str = "SLEAN_RUNS_PROGRAM";

/// Starts a program that does `steps` one after the other, its standard streams as `streams` say ([`spawn`]): the `IO.Process.Child`, never freed. The steps: `sleep MILLISECONDS`, `write FILE`, `has FILE`
/// (it fails where there's none), `stay` (it doesn't end where it's only told to), and at last `exit CODE`, or 0. The test `test` begins with [`is_one`].
pub fn start(test: &str, steps: &[&str], streams: [u8; 3]) -> usize {
    let me = std::env::current_exe().unwrap();
    let does = steps.join("\n");
    let env = [(DOES, does.as_str())];
    spawn(me.to_str().unwrap(), &alone(test), &env, streams)
}

/// In a process that [`start`] has started: it does what it's told, and ends.
pub fn is_one() {
    let Ok(does) = std::env::var(DOES) else {
        return;
    };
    for step in does.lines() {
        match step.split_once(' ').unwrap_or((step, "")) {
            ("sleep", ms) => {
                std::thread::sleep(std::time::Duration::from_millis(ms.parse().unwrap()));
            }
            ("write", file) => std::fs::write(file, "").unwrap(),
            ("has", file) => assert!(Path::new(file).exists()),
            ("exit", code) => std::process::exit(code.parse().unwrap()),
            // SAFETY: a signal that's ignored from now on. (Windows ends a program without asking it.)
            #[cfg(unix)]
            ("stay", _) => _ = unsafe { libc::signal(libc::SIGTERM, libc::SIG_IGN) },
            #[cfg(windows)]
            ("stay", _) => {}
            _ => panic!("{step}"),
        }
    }
    std::process::exit(0)
}
