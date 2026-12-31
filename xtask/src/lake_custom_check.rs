//! `cargo xtask lake-custom-check`: slean's `lake build` against Lean's in a `lakefile.lean`
//! workspace whose library needs a custom target (spec 031 FR86: user Lake code runs in
//! slean-lake, the one Lake).

use crate::lake_slean_check::STAY;
use crate::util::{Args, repo_root};
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};
use std::process::Stdio;

pub const USAGE: &str = "  lake-custom-check [--slean BIN] [--reference LAKE]
      Checks slean's `lake build` against Lean's (--reference, default $LEAN_SYSROOT/bin/lake)
      in a generated `lakefile.lean` workspace whose library `needs` a custom `target` (spec 031
      FR86): each in its own copy through the same steps (first build, no-op, `-v` no-op, the
      target's input edited under `--no-build`, then built, no-op again). Exit codes, stdout and
      stderr (each copy's directory as `<ws>`, durations aside, lines in any order) must be
      identical, but that slean leaves a module as it was where only what the library `needs` is
      another and the module's code asked for nothing of it (spec 043 FR34); a library no step
      builds needs a target that writes on every fetch, which must never run.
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
/// in the order parallel jobs register.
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

/// Runs `lake <args>` (`lake` at `exe`) in `dir`: its outcome.
fn run_lake(exe: &Path, dir: &Path, args: &[&str]) -> Result<Outcome, String> {
    let o = users_command(exe)
        .args(args)
        .current_dir(dir)
        // (else slean builds a module that stays now and then all the same, by chance, to see whether that's right: spec 043 FR34)
        .env("SLEAN_DEBUG", "none-again")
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
        // `.slean` module files; spec 017 FR45).
        let s = s.replace(".slean", ".olean");
        without_times(&s).replace(" (<time>)", "")
    };
    Ok(Outcome {
        code: o.status.code().unwrap_or(-1),
        out: norm(&o.stdout),
        err: norm(&o.stderr),
    })
}

fn edit_data(dir: &Path) -> Result<(), String> {
    write(&dir.join("data.txt"), "two\n")
}

fn keep(_: &Path) -> Result<(), String> {
    Ok(())
}

/// Each step (spec 031 FR86): its name, the edit before it, its arguments, and the modules that
/// stock Lake builds there and slean leaves as they were (spec 043 FR34, DIFFERENCES.md): their
/// library needs a file that's another one now, and their own code never asked for it.
type Step = (
    &'static str,
    fn(&Path) -> Result<(), String>,
    &'static [&'static str],
    &'static [&'static str],
);

const CUSTOM_STEPS: &[Step] = &[
    ("first build", keep, &["build"], &[]),
    ("no-op", keep, &["build"], &[]),
    ("verbose no-op", keep, &["build", "-v"], &[]),
    // Lake ends a stale `--no-build` with `IO.Process.exit 3`.
    ("stale no-build", edit_data, &["build", "--no-build"], &[]),
    ("input edited", keep, &["build"], &["Custom.A", "Custom"]),
    ("no-op again", keep, &["build"], &[]),
];

/// What stock Lake `said` ([`comparable`]) but for its lines of the modules that `stay` in slean's build. One that it didn't build has a line that slean doesn't say, so that
/// the step is wrong.
fn but_for(mut said: Vec<String>, stay: &[&str]) -> Vec<String> {
    for module in stay {
        let line = format!("✔ [_/_] Built {module}");
        match said.iter().position(|l| *l == line) {
            Some(at) => drop(said.remove(at)),
            None => said.push(format!("(stock Lake didn't build {module})")),
        }
    }
    said
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "reference"])?;
    args.check(&["slean", "reference"])?;
    let lake = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    let reference = crate::util::stock_program(args.value("reference"), "lake")?;
    let scratch = repo_root().join("target/lake-custom-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let (ours, theirs) = (scratch.join("slean"), scratch.join("lean"));
    for dir in [&ours, &theirs] {
        generate_custom(dir)?;
    }
    let mut failures = Vec::new();
    for (i, (name, edit, step_args, stay)) in CUSTOM_STEPS.iter().enumerate() {
        for dir in [&ours, &theirs] {
            edit(dir)?;
        }
        let s = run_lake(&lake, &ours, step_args)?;
        let r = run_lake(&reference, &theirs, step_args)?;
        let same = s.code == r.code
            && comparable(&s.out) == but_for(comparable(&r.out), if STAY { stay } else { &[] })
            && comparable(&s.err) == comparable(&r.err);
        println!(
            "{:>2}. {name:<14} lake {:<10} exit {}  {}",
            i + 1,
            step_args.join(" "),
            s.code,
            if same { "same as Lean's" } else { "DIFFERENT" },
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
    }
    // No step built `Other`, so nothing may have fetched `mark` (spec 031 FR86: Lake fetches only
    // what a build needs).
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

    /// spec 043 FR34: a module that slean leaves as it was has to be one that stock Lake built.
    #[test]
    fn a_module_that_stays_is_one_that_lean_built() {
        let said = comparable("✔ [4/8] Built Custom.A\n✔ [6/8] Built Custom\nstamping\n");
        assert_eq!(but_for(said.clone(), &["Custom.A", "Custom"]), ["stamping"]);
        assert_eq!(but_for(said.clone(), &[]), said);
        let none = but_for(vec!["stamping".into()], &["Custom"]);
        assert_eq!(none, ["stamping", "(stock Lake didn't build Custom)"]);
    }

    /// spec 031 FR86: slean's and Lean's builds are compared without the durations Lake's monitor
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
