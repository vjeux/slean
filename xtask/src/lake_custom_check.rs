//! `cargo xtask lake-custom-check`: slean's `lake build` against Lean's in a `lakefile.lean`
//! workspace whose library needs a custom target (spec 031 FR20).

use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub const USAGE: &str = "  lake-custom-check [--slean BIN] [--reference LAKE]
      Checks slean's `lake build` against Lean's (--reference, default $LEAN_SYSROOT/bin/lake)
      in a generated `lakefile.lean` workspace whose library `needs` a custom `target` (spec 031
      FR20): each in its own copy through the same steps (first build, no-op, `-v` no-op, the
      target's input edited under `--no-build`, then built, no-op again). Exit codes, stdout and
      stderr (each copy's directory as `<ws>`, durations aside, lines in any order) must be
      identical, and every step but the stale `--no-build` must have run natively
      (SLEAN_LOG=lake-native: the probe builds the custom target when it needs building); a
      library no step builds needs a target that writes on every fetch, which must never run.
      BIN is a slean toolchain's lake (default target/slean-toolchain/bin/lake).
";

/// One run's outcome: exit code, stdout and stderr (the workspace's directory as `<ws>`).
#[derive(Debug, PartialEq)]
struct Outcome {
    code: i32,
    out: String,
    err: String,
}

/// What a step compares of an output: its lines with Lake's job counters (`[69/74]`) blanked,
/// sorted. Jobs that run in parallel finish, and are reported, in any order.
fn comparable(text: &str) -> Vec<String> {
    let mut lines: Vec<String> = text.lines().map(without_counter).collect();
    lines.sort();
    lines
}

/// A monitor line with its job counter (`[69/74]`) as `[_/_]`: Lake's total grows as jobs register,
/// slean's native report knows it from the start.
fn without_counter(line: &str) -> String {
    let Some(i) = line.find('[') else {
        return line.to_string();
    };
    let rest = &line[i + 1..];
    let k = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    let Some(after) = rest[k..].strip_prefix('/') else {
        return line.to_string();
    };
    let n = after
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(after.len());
    if k == 0 || n == 0 || !after[n..].starts_with(']') {
        return line.to_string();
    }
    format!("{}[_/_]{}", &line[..i], &after[n + 1..])
}

/// `text` with the durations Lake's monitor prints (`(257ms)`, `(1.2s)`) as `(<time>)`.
fn without_times(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find('(') {
        out.push_str(&rest[..i]);
        let after = &rest[i + 1..];
        let digits = after
            .find(|c: char| !(c.is_ascii_digit() || c == '.'))
            .unwrap_or(after.len());
        let unit = ["ms)", "s)"]
            .into_iter()
            .find(|u| after[digits..].starts_with(u));
        match unit {
            Some(u) if digits > 0 => {
                out.push_str("(<time>)");
                rest = &after[digits + u.len()..];
            }
            _ => {
                out.push('(');
                rest = after;
            }
        }
    }
    out.push_str(rest);
    out
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    if let Some(p) = path.parent() {
        std::fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

// ----- the workspace

const CUSTOM_LAKEFILE: &str = "import Lake\nopen Lake DSL System\n\npackage custom\n\ninput_file data where\n  path := \"data.txt\"\n  text := true\n\n/-- A file made from `data.txt`, as ProofWidgets' `widgetJsAll` makes its JavaScript. -/\ntarget stamp pkg : FilePath := do\n  let src ← data.fetch\n  let out := pkg.dir / \"stamp.txt\"\n  buildFileAfterDep (text := true) out src fun srcFile => do\n    logInfo \"stamping\"\n    IO.FS.writeFile out (← IO.FS.readFile srcFile)\n\n/-- A target that writes on every fetch (as Lake's `targets` test's `caw`), for a library no build here\nneeds: probing it would write `mark.txt`. -/\ntarget mark pkg : Unit := do\n  IO.FS.writeFile (pkg.dir / \"mark.txt\") \"marked\"\n  return .nil\n\n@[default_target]\nlean_lib Custom where\n  needs := #[stamp]\n\nlean_lib Other where\n  needs := #[mark]\n";

/// The workspace in `dir`: `Custom` (two modules) needs `stamp`, made from `data.txt`.
pub(crate) fn generate_custom(dir: &Path) -> Result<(), String> {
    write(&dir.join("lakefile.lean"), CUSTOM_LAKEFILE)?;
    write(&dir.join("data.txt"), "one\n")?;
    write(
        &dir.join("Custom.lean"),
        "import Custom.A\n\ndef b : Nat := a + 1\n",
    )?;
    write(&dir.join("Custom/A.lean"), "def a : Nat := 1\n")?;
    write(&dir.join("Other.lean"), "def o : Nat := 0\n")
}

/// Runs `lake <args>` (`lake` at `exe`) in `dir`: its outcome, and the last line slean's native
/// path logged (`native: …` or `delegated …`), if any.
fn run_lake(
    exe: &Path,
    dir: &Path,
    args: &[&str],
    log: &Path,
) -> Result<(Outcome, String), String> {
    let _ = std::fs::remove_file(log);
    let o = Command::new(exe)
        .args(args)
        .current_dir(dir)
        .env_remove("SLEAN_OFF")
        // Each `lake` with its own toolchain (`LEAN_SYSROOT` would point both at one `lean`).
        .env_remove("LEAN_SYSROOT")
        // The runner's entry answers slean's probes (spec 031 FR25), and only it builds what a
        // probe needs (FR20); ignored once it is the only answerer.
        .env(
            "SLEAN_DEBUG",
            crate::util::list_env("SLEAN_DEBUG", &["lake-runner-entry".to_string()]),
        )
        .env(
            "SLEAN_LOG",
            crate::util::list_env("SLEAN_LOG", &[format!("lake-native={}", log.display())]),
        )
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("{}: {e}", exe.display()))?;
    let ws = dir.display().to_string();
    // Each `lake` runs the `lean` beside it (as given, or through the links to it that Lake
    // resolves), and a job shows its time only past a threshold.
    let mut leans = vec![exe.with_file_name("lean").display().to_string()];
    if let Ok(real) = std::fs::canonicalize(exe.with_file_name("lean")) {
        leans.push(real.display().to_string());
    }
    if let Ok(real_dir) = std::fs::canonicalize(exe.parent().unwrap_or(Path::new("."))) {
        leans.push(real_dir.join("lean").display().to_string());
    }
    let norm = |b: &[u8]| {
        let mut s = String::from_utf8_lossy(b).replace(&ws, "<ws>");
        for l in &leans {
            s = s.replace(l.as_str(), "<lean>");
        }
        // A module's file is a `.slean` where stock Lean's is an `.olean` (DIFFERENCES.md:
        // `.slean` module files; spec 038 FR2).
        let s = s.replace(".slean", ".olean");
        without_times(&s).replace(" (<time>)", "")
    };
    let path = std::fs::read_to_string(log)
        .unwrap_or_default()
        .lines()
        .last()
        .unwrap_or("")
        .to_string();
    Ok((
        Outcome {
            code: o.status.code().unwrap_or(-1),
            out: norm(&o.stdout),
            err: norm(&o.stderr),
        },
        path,
    ))
}

fn edit_data(dir: &Path) -> Result<(), String> {
    write(&dir.join("data.txt"), "two\n")
}

fn keep(_: &Path) -> Result<(), String> {
    Ok(())
}

/// Each step (spec 031 FR20), whether slean must have built natively, its arguments. A build
/// whose custom target needs building is native too: the probe builds it with Lake's own code.
const CUSTOM_STEPS: &[(&str, fn(&Path) -> Result<(), String>, bool, &[&str])] = &[
    ("first build", keep, true, &["build"]),
    ("no-op", keep, true, &["build"]),
    ("verbose no-op", keep, true, &["build", "-v"]),
    // Lake ends a stale `--no-build` with `IO.Process.exit 3`.
    ("stale no-build", edit_data, false, &["build", "--no-build"]),
    ("input edited", keep, true, &["build"]),
    ("no-op again", keep, true, &["build"]),
];

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "reference"])?;
    args.check(&["slean", "reference"])?;
    let lake = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    let reference = match args.value("reference") {
        Some(r) => PathBuf::from(r),
        None => PathBuf::from(
            std::env::var_os("LEAN_SYSROOT").ok_or("set LEAN_SYSROOT or pass --reference")?,
        )
        .join("bin/lake"),
    };
    let scratch = repo_root().join("target/lake-custom-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let (ours, theirs) = (scratch.join("slean"), scratch.join("lean"));
    for dir in [&ours, &theirs] {
        generate_custom(dir)?;
    }
    let log = scratch.join("native.log");
    let mut failures = Vec::new();
    for (i, (name, edit, native, step_args)) in CUSTOM_STEPS.iter().enumerate() {
        for dir in [&ours, &theirs] {
            edit(dir)?;
        }
        let (s, path) = run_lake(&lake, &ours, step_args, &log)?;
        let (r, _) = run_lake(&reference, &theirs, step_args, &log)?;
        let same = s.code == r.code
            && comparable(&s.out) == comparable(&r.out)
            && comparable(&s.err) == comparable(&r.err);
        println!(
            "{:>2}. {name:<14} lake {:<10} exit {}  {}  slean: {}",
            i + 1,
            step_args.join(" "),
            s.code,
            if same { "same as Lean's" } else { "DIFFERENT" },
            if path.is_empty() { "?" } else { &path }
        );
        if !same {
            let dir = scratch.join(format!("step{}", i + 1));
            write(&dir.join("slean.out"), &s.out)?;
            write(&dir.join("slean.err"), &s.err)?;
            write(&dir.join("lean.out"), &r.out)?;
            write(&dir.join("lean.err"), &r.err)?;
            failures.push(format!(
                "step {} ({name}): texts in {}",
                i + 1,
                dir.display()
            ));
        }
        if *native && !path.starts_with("native") {
            failures.push(format!("step {} ({name}): not native ({path})", i + 1));
        }
    }
    // No step built `Other`, so nothing may have fetched `mark` (spec 031 FR20: only the plan's
    // libraries are probed).
    for (side, dir) in [("slean", &ours), ("Lean", &theirs)] {
        if dir.join("mark.txt").exists() {
            failures.push(format!(
                "{side}: mark.txt exists: a library no build needed was fetched"
            ));
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("lake-custom-check:\n  {}", failures.join("\n  ")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR20: slean's and Lean's builds are compared without the durations Lake's monitor
    /// prints, which no two runs share, and without the order in which parallel jobs finish.
    #[test]
    fn monitor_durations_are_not_compared() {
        assert_eq!(
            without_times("✔ [3/71] Built Dep (257ms)\n✔ [5/71] Built M (1.2s)\n(x) (12) (3m)"),
            "✔ [3/71] Built Dep (<time>)\n✔ [5/71] Built M (<time>)\n(x) (12) (3m)"
        );
        // Jobs reported in another order, their counters with them.
        assert_eq!(
            comparable(
                "ℹ [69/74] Replayed Bench\nℹ [71/74] Replayed Extra\nBuild completed successfully (74 jobs).\n"
            ),
            comparable(
                "ℹ [69/74] Replayed Extra\nℹ [71/74] Replayed Bench\nBuild completed successfully (74 jobs).\n"
            )
        );
        assert_ne!(
            comparable("✔ [1/2] Built A\n"),
            comparable("✔ [1/2] Built B\n")
        );
    }
}
