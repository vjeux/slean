//! What a program sees of the runtime where Lean versions differ (spec 036 FR3): sockets, timers,
//! signals, the errors of file and system calls, child processes. Each program of tests/version
//! runs through the toolchain's `lean` (`cargo xtask slean`) and prints what stock Lean of this
//! branch's version printed (`<program>.expected`, recorded with that release). A merge of main
//! brings main's runtime, for another version; these say which of its behavior is not this one's.
//! Skipped, with a note, when the toolchain is not built.

use std::path::{Path, PathBuf};
use std::process::Command;

fn lean() -> Option<PathBuf> {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/slean-toolchain/bin/lean");
    p.exists().then_some(p)
}

/// The output of `program` of tests/version run with `args`, and its exit code when not 0.
fn output(lean: &Path, program: &str, args: &[&str]) -> String {
    let out = Command::new(lean)
        .arg("--run")
        .arg(program)
        .args(args)
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/version"))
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
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let got = output(&lean, "io_errors.lean", &[]);
    assert_eq!(got, include_str!("version/io_errors.expected"));
}

#[test]
fn child_processes_are_this_versions() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let got = output(&lean, "process.lean", &[]);
    assert_eq!(got, include_str!("version/process.expected"));
}

/// Each case waits a few tens of milliseconds for what must or must not have happened, which a busy
/// machine may need longer for: a case that differs runs up to 4 more times. Another version's
/// behavior differs every time.
#[test]
fn sockets_timers_and_signals_are_this_versions() {
    let Some(lean) = lean() else {
        eprintln!("skipped: no target/slean-toolchain/bin/lean (`cargo xtask slean`)");
        return;
    };
    let mut cases = 0;
    let mut wrong = Vec::new();
    for case in include_str!("version/net_events.expected")
        .split("== ")
        .filter(|c| !c.is_empty())
    {
        let (name, want) = case.split_once('\n').expect("a case's name and its output");
        cases += 1;
        let mut got = String::new();
        let right = (0..5).any(|_| {
            got = output(&lean, "net_events.lean", &[name]);
            got == want
        });
        if !right {
            wrong.push(format!("{name}:\n--- stock Lean\n{want}--- slean\n{got}"));
        }
    }
    assert!(cases > 20, "{cases} cases");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
