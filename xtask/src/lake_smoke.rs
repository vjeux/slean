//! spec 004 FR53: the lander's Lake smoke check. Before a union lands, its toolchain makes, builds
//! and runs a new package (`lake new smoke`, `lake build`, `lake exe smoke`), a few seconds once
//! the toolchain is built (vjeux, Dec 19 12:35 PT, relayed by the coordinator: d75afe6c's "pack
//! Expr row 1 invalid reference" broke every run of the toolchain, which no type-check sees, and
//! held three lanes for 40 minutes after it landed).

use slean_oracle::toolchain::users_command;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

/// What `lake exe smoke` prints in a package `lake new` made (its `Main.lean`'s greeting).
const GREETING: &str = "Hello, world!";

/// A package whose program calls a function of its own other module and one of a module of Lean's library.
const OVER_THE_LIBRARY: [(&str, &str); 3] = [
    (
        "lakefile.toml",
        "name = \"says\"\ndefaultTargets = [\"says\"]\n\n[[lean_lib]]\nname = \"Takes\"\n\n[[lean_exe]]\nname = \"says\"\nroot = \"Says\"\n",
    ),
    ("Takes.lean", "def other : String := \"x\"\n"),
    (
        "Says.lean",
        "import Takes\nimport Std.Http.Data.Status\n\ndef main : IO Unit := IO.println s!\"{Std.Http.Status.reasonPhrase .ok} {other}\"\n",
    ),
];

pub const USAGE: &str = "  lake-smoke
      spec 004 FR53: builds the toolchain (`cargo xtask slean`, incremental), then runs `lake new
      smoke`, `lake build` and `lake exe smoke` with it in target/lake-smoke, with caches of its
      own; then builds and runs a second package, whose program uses a module of its own and one of
      Lean's library. Fails when a step fails or a program does not print what it must. The lander
      runs it on each union before it lands.
";

pub fn cli(_args: impl Iterator<Item = String>) -> Result<(), String> {
    run(&crate::util::repo_root())
}

/// [`USAGE`]'s check in `root`.
pub fn run(root: &Path) -> Result<(), String> {
    // spec 004 FR19: beside the union's type-check (pre-push's longest phase, its critical path one
    // crate's frontend), the smoke check's builds and runs yield the CPU: this thread, and so every
    // process it starts, runs at niceness 5 (Linux: a thread's own priority, inherited by children).
    lower_this_threads_priority();
    // A core of the same sources stands in for a missing one: rebuilding all 2,591 modules after
    // each code-generation change or core-layout bump took pre-push past five minutes (Dec 20:
    // lake-smoke 69–382 s after the type-check); post-merge builds the exact core, and so does a
    // smoke check failing with a stand-in before it fails.
    crate::stdlib::build_slean(["--core-of-any-compiler".to_string()].into_iter())?;
    let toolchain = root.join("target/slean-toolchain");
    match smoke(root) {
        Err(e) if crate::dev_core::stood_in(&toolchain).is_some() => {
            eprintln!(
                "pre-push: lake-smoke failed with a stand-in core; building the exact core and checking again (spec 004 FR53):\n{e}"
            );
            crate::stdlib::build_slean(std::iter::empty())?;
            smoke(root)
        }
        r => r,
    }
}

/// `lake new smoke`, `lake build` and `lake exe smoke` with `root`'s toolchain ([`USAGE`]).
fn smoke(root: &Path) -> Result<(), String> {
    let bin = root.join("target/slean-toolchain/bin");
    let scratch = root.join("target/lake-smoke");
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    let path = std::env::join_paths(std::iter::once(bin.clone()).chain(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    )))
    .map_err(|e| format!("lake-smoke: PATH: {e}"))?;
    let lake = |dir: &Path, args: &[&str]| -> Result<String, String> {
        let o = users_command(bin.join("lake"))
            .args(args)
            .current_dir(dir)
            .env("PATH", &path)
            .env("XDG_CACHE_HOME", scratch.join("cache"))
            .env("LAKE_CACHE_DIR", scratch.join("lake-cache"))
            .output()
            .map_err(|e| format!("lake-smoke: lake {}: {e}", args.join(" ")))?;
        let text =
            String::from_utf8_lossy(&o.stdout).to_string() + &String::from_utf8_lossy(&o.stderr);
        if o.status.success() {
            Ok(text)
        } else {
            Err(format!(
                "lake-smoke: `lake {}` failed ({}):\n{}",
                args.join(" "),
                o.status,
                tail(&text)
            ))
        }
    };
    let started = Instant::now();
    lake(&scratch, &["new", "smoke"])?;
    let pkg = scratch.join("smoke");
    lake(&pkg, &["build"])?;
    of_the_toolchain(
        &lake(&pkg, &["env", "printenv", "LEAN_SYSROOT"])?,
        &root.join("target/slean-toolchain"),
    )?;
    greeted(&lake(&pkg, &["exe", "smoke"])?, GREETING)?;
    // md-block's (Dec 21): a program over a module of its own package and a module of Lean's library.
    let pkg = scratch.join("over-the-library");
    std::fs::create_dir_all(&pkg).map_err(|e| format!("{}: {e}", pkg.display()))?;
    for (file, text) in OVER_THE_LIBRARY {
        std::fs::write(pkg.join(file), text).map_err(|e| format!("{file}: {e}"))?;
    }
    lake(&pkg, &["build"])?;
    greeted(&lake(&pkg, &["exe", "says"])?, "OK x")?;
    eprintln!(
        "pre-push: lake-smoke passed in {:.1} s (spec 004 FR53)",
        started.elapsed().as_secs_f64()
    );
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// The smoke check's niceness (spec 004 FR19): its builds yield to the type-check beside it.
const SMOKE_NICENESS: &str = "5";

/// Lowers the calling thread's priority to [`SMOKE_NICENESS`] with `renice` on its thread id (Linux:
/// `/proc/thread-self` names it), so that the processes it starts inherit it; elsewhere, or when
/// that fails, it keeps its priority.
fn lower_this_threads_priority() {
    let Ok(link) = std::fs::read_link("/proc/thread-self") else {
        return;
    };
    let Some(tid) = link.file_name().map(|t| t.to_string_lossy().to_string()) else {
        return;
    };
    let _ = Command::new("renice")
        .args(["-n", SMOKE_NICENESS, "-p", &tid])
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status();
}

/// The toolchain whose library Lake gave the package's `lean` (`used`, as `lake env` prints it) is the
/// one the check is of. Dec 21: the lander's own `LEAN_SYSROOT`, stock Lean's for the tests that
/// compare with it, reached this check's `lake`, which built the package on stock Lean's library
/// and passed, while every new package failed with slean's.
fn of_the_toolchain(used: &str, toolchain: &Path) -> Result<(), String> {
    let real = |p: &Path| {
        p.canonicalize()
            .map_err(|e| format!("{}: {e}", p.display()))
    };
    let used = Path::new(used.trim());
    if real(used)? == real(toolchain)? {
        return Ok(());
    }
    Err(format!(
        "lake-smoke: Lake built the package with the library of {}, not of {}: this checked nothing of it",
        used.display(),
        toolchain.display()
    ))
}

/// The program's output holds `greeting`.
fn greeted(out: &str, greeting: &str) -> Result<(), String> {
    if out.contains(greeting) {
        Ok(())
    } else {
        Err(format!(
            "lake-smoke: the program printed {:?}, not {greeting:?}",
            tail(out)
        ))
    }
}

/// The last lines of a step's output, for its error.
fn tail(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(15)..].join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR53: the smoke executable passes when it prints its greeting; output without it
    /// (a crash's last words, nothing) fails, naming what it printed (positive controls).
    #[test]
    fn the_smoke_executable_must_greet() {
        assert!(greeted("Hello, world!\n", GREETING).is_ok());
        let e = greeted(
            "INTERNAL PANIC: pack Expr row 1 invalid reference",
            GREETING,
        )
        .unwrap_err();
        assert!(e.contains("invalid reference"), "{e}");
        assert!(greeted("", GREETING).is_err());
    }

    /// spec 004 FR53: a package built with another toolchain's library is no check of this one.
    #[test]
    fn the_smoke_package_is_built_with_the_toolchains_library() {
        let dir = std::env::temp_dir().join(format!("slean-smoke-{}", std::process::id()));
        let (own, other) = (dir.join("own"), dir.join("other"));
        for d in [&own, &other] {
            std::fs::create_dir_all(d).unwrap();
        }
        assert!(of_the_toolchain(&format!("{}\n", own.display()), &own).is_ok());
        let e = of_the_toolchain(&other.display().to_string(), &own).unwrap_err();
        assert!(e.contains("checked nothing"), "{e}");
        assert!(of_the_toolchain("", &own).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR53: no check starts a toolchain's `lake` or `leanchecker`, which read their library
    /// from `LEAN_SYSROOT`, with the caller's: each goes through `users_command` or `clean_env`, or
    /// says what `LEAN_SYSROOT` it means.
    #[test]
    fn no_check_gives_a_toolchains_tools_the_callers_library() {
        let starts = |l: &str| {
            let at = l.find("Command::new(").or_else(|| l.find("Spec::new("));
            let tool = at.is_some_and(|at| {
                let of = l[at..].split_once('(').map_or("", |(_, a)| a);
                of.starts_with("lake")
                    || of.contains("join(\"lake\")")
                    || of.contains("leanchecker")
                    || of.contains("bin/lake")
                    || of.starts_with("&lake")
                    || of.starts_with("reference_lake")
            });
            tool && !l.contains("clean_env(") && !l.trim_start().starts_with("//")
        };
        assert!(starts("let mut c = Command::new(bin.join(\"lake\"))"));
        assert!(!starts(
            "let s = clean_env(Spec::new(bin.join(\"lake\"), dir));"
        ));
        let mut wrong = vec![];
        for e in std::fs::read_dir(crate::util::repo_root().join("xtask/src")).unwrap() {
            let f = e.unwrap().path();
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            let lines: Vec<&str> = text.lines().collect();
            for (i, l) in lines.iter().enumerate() {
                let said = lines[i..lines.len().min(i + 40)]
                    .iter()
                    .any(|l| l.contains("\"LEAN_SYSROOT\""));
                if starts(l) && !said && !f.ends_with("lake_smoke.rs") {
                    wrong.push(format!("{}:{}: {}", f.display(), i + 1, l.trim()));
                }
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    }

    /// spec 004 FR19: the smoke check's thread lowers its own priority to niceness 5, which the
    /// processes it starts inherit, and leaves the other threads' alone (positive control: a
    /// thread that does not call it keeps the process's niceness). Linux only.
    #[test]
    fn the_smoke_checks_thread_yields_to_the_type_check() {
        let niceness = |pid: String| -> Option<i64> {
            let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
            stat.rsplit_once(')')?
                .1
                .split_whitespace()
                .nth(16)?
                .parse()
                .ok()
        };
        let Some(before) = niceness(std::process::id().to_string()) else {
            return;
        };
        let child = std::thread::spawn(move || {
            lower_this_threads_priority();
            let tid = std::fs::read_link("/proc/thread-self").ok()?;
            let tid = tid.file_name()?.to_string_lossy().to_string();
            let own = niceness(format!("{}/task/{tid}", std::process::id()))?;
            let out = Command::new("sh")
                .args(["-c", "cut -d' ' -f19 /proc/self/stat"])
                .output()
                .ok()?;
            let inherited: i64 = String::from_utf8_lossy(&out.stdout).trim().parse().ok()?;
            Some((own, inherited))
        });
        if let Some((own, inherited)) = child.join().unwrap() {
            assert_eq!(own, before.max(5));
            assert_eq!(inherited, own);
        }
        assert_eq!(niceness(std::process::id().to_string()), Some(before));
    }
}
