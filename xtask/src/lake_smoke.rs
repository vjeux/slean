//! spec 004 FR53: `cargo xtask lake-smoke`: a toolchain makes, builds and runs a new package (`lake new smoke`, `lake build`,
//! `lake exe smoke`), a few seconds that no type-check stands in for (Dec 19: "pack Expr row 1 invalid reference" broke
//! every run of the toolchain and held three people for 40 minutes; Dec 21: `lake build` of every new package was broken on
//! main for half an hour).

use slean_oracle::toolchain::users_command;
use std::path::Path;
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

pub const USAGE: &str = "  lake-smoke [--toolchain DIR]
      spec 004 FR53: runs `lake new smoke`, `lake build` and `lake exe smoke` with the toolchain DIR (default
      target/slean-toolchain) in target/lake-smoke, with caches of its own; then builds and runs a second package, whose
      program uses a module of its own and one of Lean's library. Fails when a step fails or a program does not print what
      it must.
";

pub fn cli(args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let args = crate::util::Args::parse(args, &["toolchain"])?;
    let own = || root.join("target/slean-toolchain");
    let toolchain = args.value("toolchain").map_or_else(own, Into::into);
    let toolchain = toolchain
        .canonicalize()
        .map_err(|e| format!("{}: {e}", toolchain.display()))?;
    smoke(&root, &toolchain)
}

/// [`USAGE`]'s check of `toolchain`, below `root`.
fn smoke(root: &Path, toolchain: &Path) -> Result<(), String> {
    let bin = toolchain.join("bin");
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
        toolchain,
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
    eprintln!("lake-smoke: ok, {:.1} s", started.elapsed().as_secs_f64());
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// The toolchain whose library Lake gave the package's `lean` (`used`, as `lake env` prints it) is the
/// one the check is of. Dec 21: the caller's `LEAN_SYSROOT`, stock Lean's for the tests that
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

    /// spec 004 FR53: no check and no test starts a tool of a toolchain that takes its library from `LEAN_SYSROOT` or `LEAN_PATH`
    /// (`lake`, `leanchecker`, `leanexport`, `repl`) with the caller's, which is stock Lean's: each goes through `users_command`,
    /// `slean_tool` or `clean_env`, or says what `LEAN_SYSROOT` it means. (`lean` itself has its own library whatever that says, but
    /// starts others: `serve`, `repl` and the language server's workers. A process of slean's that has taken another one's says so,
    /// FR88.)
    #[test]
    fn no_check_gives_a_toolchains_tools_the_callers_library() {
        let starts = |l: &str| {
            let at = l.find("Command::new(").or_else(|| l.find("Spec::new("));
            let tool = at.is_some_and(|at| {
                let of = l[at..].split_once('(').map_or("", |(_, a)| a);
                let named = |tool: &str| {
                    let quoted = [format!("\"{tool}\""), format!("bin/{tool}\"")];
                    of.starts_with(tool)
                        || of.starts_with(&format!("&{tool}"))
                        || quoted.iter().any(|q| of.contains(q))
                };
                [
                    "lake",
                    "leanchecker",
                    "checker",
                    "leanexport",
                    "repl",
                    "reference_lake",
                ]
                .iter()
                .any(|tool| named(tool))
            });
            tool && !l.contains("clean_env(") && !l.trim_start().starts_with("//")
        };
        for (line, is) in [
            ("let mut c = Command::new(bin.join(\"lake\"))", true),
            ("let out = Command::new(toolchain.join(\"bin/repl\"))", true),
            ("let out = Command::new(&checker)", true),
            (
                "let s = clean_env(Spec::new(bin.join(\"lake\"), dir));",
                false,
            ),
            ("let mut c = users_command(bin.join(\"lake\"))", false),
            ("Command::new(&program)", false),
        ] {
            assert_eq!(starts(line), is, "{line}");
        }
        let root = crate::util::repo_root();
        let mut files = Vec::new();
        crate::util::walk(&root.join("xtask/src"), &mut files);
        for crates in ["engines", "ports", "crates"] {
            let Ok(all) = std::fs::read_dir(root.join(crates)) else {
                continue;
            };
            // (slean-start's tests start a `lake.exe` whose `lean.exe` is one of theirs)
            for of in all.flatten().filter(|of| of.file_name() != "slean-start") {
                crate::util::walk(&of.path().join("tests"), &mut files);
            }
        }
        files.retain(|f| f.extension().is_some_and(|x| x == "rs"));
        assert!(files.len() > 300, "{}", files.len());
        let mut wrong = vec![];
        for f in files {
            let text = std::fs::read_to_string(&f).unwrap();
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
}
