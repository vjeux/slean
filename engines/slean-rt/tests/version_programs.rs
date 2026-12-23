//! What a program sees of the runtime where Lean versions differ (spec 036 FR3): sockets, timers,
//! signals, the errors of file and system calls, child processes. Each program of tests/version
//! runs through slean's toolchain and through stock Lean of this branch's version (spec 004 FR71),
//! and prints the same. A merge of main brings main's runtime, for another version; these say which
//! of its behavior is not this one's.

use std::path::{Path, PathBuf};
use std::process::Command;

/// slean's toolchain and stock Lean's.
fn both() -> Option<[PathBuf; 2]> {
    Some([
        slean_test_env::slean_toolchain()?,
        slean_test_env::stock_lean()?,
    ])
}

/// What `program` of tests/version prints when the `lean` of the toolchain at `dir` runs it with
/// `args`, and its exit code when not 0.
fn output(dir: &Path, program: &str, args: &[&str]) -> String {
    let lean = dir.join("bin").join("lean");
    let out = Command::new(&lean)
        .arg("--run")
        .arg(program)
        .args(args)
        .current_dir(slean_test_env::root().join("engines/slean-rt/tests/version"))
        .env("PV=x", "1")
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_PATH")
        .output()
        .unwrap_or_else(|e| panic!("{}: {e}", lean.display()));
    let mut text = String::from_utf8_lossy(&out.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&out.stderr));
    if !out.status.success() {
        text.push_str(&format!("{}\n", out.status));
    }
    text
}

#[test]
fn file_and_system_errors_are_this_versions() {
    let Some([slean, stock]) = both() else {
        return;
    };
    let of = |lean| output(lean, "io_errors.lean", &[]);
    assert_eq!(of(&slean), of(&stock));
}

#[test]
fn child_processes_are_this_versions() {
    let Some([slean, stock]) = both() else {
        return;
    };
    let of = |lean| output(lean, "process.lean", &[]);
    assert_eq!(of(&slean), of(&stock));
}

/// The cases of tests/version/net_events.lean.
const CASES: [&str; 28] = [
    "accept-not-listening",
    "accept-twice",
    "try-accept-not-listening",
    "try-accept-none",
    "accept-after-two-connects",
    "recv-0",
    "recv-parts",
    "send-nothing",
    "send-unconnected",
    "cancel-accept",
    "listen-twice",
    "signal-between",
    "signal-cancel-repeating",
    "signal-cancel-once",
    "signal-bad",
    "signal-stop",
    "timer-0-repeating",
    "timer-repeating",
    "timer-once",
    "udp",
    "keepalive",
    "shutdown-twice",
    "shutdown-unconnected",
    "signal-bad-twice",
    "connect-refused",
    "bind-taken",
    "loop",
    "system",
];

/// Each case waits a few tens of milliseconds for what must or must not have happened, which a busy
/// machine may need longer for: a case that differs runs up to 4 more times, on both sides. Another
/// version's behavior differs every time.
#[test]
fn sockets_timers_and_signals_are_this_versions() {
    let Some([slean, stock]) = both() else {
        return;
    };
    let mut wrong = Vec::new();
    for name in CASES {
        let of = |lean| output(lean, "net_events.lean", &[name]);
        let mut said = [of(&slean), of(&stock)];
        assert!(!said[1].is_empty() && !said[1].starts_with("no case"));
        for _ in 0..4 {
            if said[0] == said[1] {
                break;
            }
            said = [of(&slean), of(&stock)];
        }
        let [got, want] = said;
        if got != want {
            wrong.push(format!("{name}:\n--- stock Lean\n{want}--- slean\n{got}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
