//! Children that a process of slean's starts give their exit statuses also where `SIGCHLD` came ignored, as official Lean
//! v4.37.0's do (spec 036 FR3): `lake build`'s own (the C compiler, `git`), `lean`'s, and a compiled program's. On slean's
//! toolchain. The process is started by `env --ignore-signal=CHLD`, whose children inherit the ignored signal: the test
//! checks that first in what the system says of one (`SigIgn`). Linux alone: macOS wasn't tried.
#![cfg(target_os = "linux")]

use std::path::{Path, PathBuf};
use std::process::Command;

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `program args` started with `SIGCHLD` ignored, in `dir`, with the toolchain first in `PATH`: its exit code and its
/// output, both streams.
fn ignored(toolchain: &Path, dir: &Path, program: &str, args: &[&str]) -> (Option<i32>, String) {
    let path = format!("{}:/usr/bin:/bin", toolchain.join("bin").display());
    let out = Command::new("env")
        .args(["--ignore-signal=CHLD", program])
        .args(args)
        .current_dir(dir)
        .env("PATH", path)
        .env("SLEAN_CDN", "0")
        .env("LAKE_NO_CACHE", "1")
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.code(), text)
}

/// A program that starts three children and waits for each (one that succeeds, one that exits with 3, one killed by
/// `SIGKILL`), then runs a fourth with `IO.Process.output`. Its answers, worked out by hand: 0, 3, 137 (bash's `128 +
/// signal`), and 4 with what the child printed.
const MAIN: &str = r#"import Dep

def main : IO Unit := do
  for (c, a) in [("true", #[]), ("sh", #["-c", "exit 3"]), ("sh", #["-c", "kill -9 $$"])] do
    let child ← IO.Process.spawn { cmd := c, args := a }
    try
      let code ← child.wait
      IO.println s!"{c} {a.toList}: {code}"
    catch e => IO.println s!"{c} {a.toList}: wait fails: {e}"
  try
    let o ← IO.Process.output { cmd := "sh", args := #["-c", "echo hello; exit 4"] }
    IO.println s!"output: {o.exitCode} {o.stdout.trimAscii}"
  catch e => IO.println s!"output fails: {e}"
"#;

/// `SIGCHLD`'s number on Linux.
const SIGCHLD: u32 = 17;

const ANSWERS: [&str; 4] = [
    "true []: 0",
    "sh [-c, exit 3]: 3",
    "sh [-c, kill -9 $$]: 137",
    "output: 4 hello",
];

/// spec 036 FR3: with `SIGCHLD` ignored, `lake build` of a package with an executable and a dependency by `git` builds (its
/// C compiler and `git` give their statuses: a failed `git diff` would read as local changes), the program it built answers
/// as by hand, and so does `lean --run` of the same file without the dependency, started with the signal ignored.
#[test]
fn children_answer_where_sigchld_came_ignored() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = Dir(std::env::temp_dir().join(format!("slean-sigchld-{}", std::process::id())));
    let (pkg, dep) = (dir.0.join("pkg"), dir.0.join("dep"));
    for d in [&pkg, &dep] {
        std::fs::create_dir_all(d).unwrap();
    }
    std::fs::write(
        dep.join("lakefile.toml"),
        "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n",
    )
    .unwrap();
    std::fs::write(dep.join("Dep.lean"), "def d := 7\n").unwrap();
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["add", "-A"],
        &["commit", "-q", "-m", "dep"],
    ] {
        let ok = Command::new("git")
            .args(["-c", "user.name=a", "-c", "user.email=a@example.com"])
            .args(args)
            .current_dir(&dep)
            .status()
            .unwrap();
        assert!(ok.success(), "git {args:?}");
    }
    std::fs::write(
        pkg.join("lakefile.toml"),
        format!(
            "name = \"pkg\"\ndefaultTargets = [\"chld\"]\n[[require]]\nname = \"dep\"\ngit = \"file://{}\"\nrev = \"main\"\n\
             [[lean_exe]]\nname = \"chld\"\nroot = \"Main\"\n",
            dep.display()
        ),
    )
    .unwrap();
    std::fs::write(pkg.join("Main.lean"), MAIN).unwrap();
    // (the same without the dependency, for `lean` itself: `lake env` would start it with every signal at its default)
    std::fs::write(pkg.join("Run.lean"), MAIN.replacen("import Dep\n", "", 1)).unwrap();
    // (the positive control: what `env` starts has the signal ignored)
    let (_, status) = ignored(&toolchain, &pkg, "cat", &["/proc/self/status"]);
    let ign = status
        .lines()
        .find_map(|l| l.strip_prefix("SigIgn:"))
        .expect("SigIgn");
    let ign = u64::from_str_radix(ign.trim(), 16).unwrap();
    assert_ne!(
        ign & 1 << (SIGCHLD - 1),
        0,
        "SIGCHLD isn't ignored in what `env` starts: {ign:#x}"
    );
    let (code, out) = ignored(&toolchain, &pkg, "lake", &["build"]);
    assert_eq!(code, Some(0), "lake build: {out}");
    assert!(!out.contains("local changes"), "lake build: {out}");
    let (code, out) = ignored(&toolchain, &pkg, ".lake/build/bin/chld", &[]);
    assert_eq!(
        (code, out.lines().collect::<Vec<_>>()),
        (Some(0), ANSWERS.to_vec()),
        "the program"
    );
    let (code, out) = ignored(&toolchain, &pkg, "lean", &["--run", "Run.lean"]);
    assert_eq!(
        (code, out.lines().collect::<Vec<_>>()),
        (Some(0), ANSWERS.to_vec()),
        "lean --run"
    );
}
