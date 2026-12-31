//! An import of many modules that each have a file of their own, in a process that may have few files open (spec 017 FR83): what a login gives is 1,024 on Linux and 256 on macOS, and a
//! Mathlib that was built on the machine is 9,117 of them. On slean's toolchain.
#![cfg(unix)]

use std::path::{Path, PathBuf};
use std::process::Command;

const MODULES: usize = 150;
/// How many files the importing tool may have open, whatever it asks for: fewer than there are modules.
const ALLOWED: usize = 64;

/// A directory that goes with this.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The toolchain's program `name`, which finds the modules in `dir`, started by a shell that lets it have `files` open.
fn tool(toolchain: &Path, name: &str, dir: &Path, files: usize) -> Command {
    let its = slean_test_env::slean_tool(toolchain, name);
    let mut shell = Command::new("sh");
    let start = format!("ulimit -n {files} && exec \"$0\" \"$@\"");
    shell.args(["-c", &start]).arg(its.get_program());
    for (name, value) in its.get_envs() {
        match value {
            Some(value) => shell.env(name, value),
            None => shell.env_remove(name),
        };
    }
    shell.current_dir(dir).env("LEAN_PATH", dir);
    shell
}

/// spec 017 FR83: a module's own file doesn't stay open once it's read, so an import may have more of them than the process may have files open. (Dec 30, 2026, found before it landed: `import
/// Mathlib` over a Mathlib that was built on the machine had 9,122 files open, and where a login gives 1,024 it said of a module that's there that it doesn't exist.) Whoever else opens
/// them has none open either: `leanchecker`, and a `lean` that goes on from a snapshot. (Until Dec 31, 2026 these had all: "opening the closure: …: Too many open files".)
#[test]
fn an_import_of_more_files_than_may_be_open() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir(std::env::temp_dir().join(format!("slean-many-files-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&dir.0);
    std::fs::create_dir_all(dir.0.join("Many")).unwrap();
    let mut all = String::new();
    for i in 0..MODULES {
        let text =
            format!("theorem Many.t{i} : {i} + 1 = Nat.succ {i} := rfl\ndef Many.n{i} := {i}\n");
        std::fs::write(dir.0.join(format!("Many/M{i}.lean")), text).unwrap();
        all += &format!("import Many.M{i}\n");
    }
    // (a few at a time: each is a process)
    let modules: Vec<usize> = (0..MODULES).collect();
    for some in modules.chunks(16) {
        let start = |i: &usize| {
            let (made, source) = (format!("Many/M{i}.slean"), format!("Many/M{i}.lean"));
            tool(&toolchain, "lean", &dir.0, 1024)
                .args(["-o", &made, &source])
                .spawn()
                .unwrap()
        };
        let started: Vec<_> = some.iter().map(start).collect();
        for mut process in started {
            assert!(process.wait().unwrap().success());
        }
    }
    let last = MODULES - 1;
    all += &format!(
        "theorem all_of_them : Many.n{last} = {last} := rfl\n#eval Many.n{last} + Many.n7\n#print axioms Many.t{last}\n"
    );
    std::fs::write(dir.0.join("All.lean"), all).unwrap();
    let says = |name: &str, args: &[&str]| {
        let out = tool(&toolchain, name, &dir.0, ALLOWED).args(args).output();
        let out = out.unwrap();
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{name}: {}: {said}", out.status);
        said.into_owned()
    };
    // (what they come to is worked out by hand)
    let said = says("lean", &["-o", "All.slean", "All.lean"]);
    assert_eq!(said, "156\n'Many.t149' does not depend on any axioms\n");
    assert_eq!(says("leanchecker", &["All"]), "");
    for snapshot in ["--incr-save=All.snap", "--incr-load=All.snap"] {
        assert_eq!(says("lean", &[snapshot, "All.lean"]), said, "{snapshot}");
    }
}
