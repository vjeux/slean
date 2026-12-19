//! `cargo xtask coverage` (spec 006 FR11, Stage 5's deletion list): the functions of the port
//! crates a corpus executes, measured. A toolchain built with `-C instrument-coverage` (in a
//! worktree of HEAD under `target/coverage`, with its own target directory, so that the normal
//! build is left as it is), its Lean core a package pack as released, runs `oracle lean-tests`,
//! every `lean` by itself (each writes its profile as it exits); the
//! profiles merged (`llvm-profdata`), the binary's functions counted (`llvm-cov export`).
//!
//! The report (`target/coverage/report.json`) records, per source file, each function by its
//! first line and whether any of its instantiations ran. `--save FILE` keeps it as a baseline;
//! `--against FILE` lists the functions the baseline ran and this run never did: what a landing
//! made unreachable (a native engine answering where the `Obj` port did), which Stage 5 deletes
//! once its callers are checked. Never executed is not dead: a port reached through its symbol by
//! compiled code, or a feature no test of the corpus uses, stays.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str =
    "  coverage [--crate DIR]... [--filter S]... [--jobs N] [--work-dir DIR] [--skip-build]
           [--skip-run] [--save FILE] [--against FILE]
      spec 006 FR11 (Stage 5): the functions of the crates under each DIR (default
      ports/slean-lean) that `oracle lean-tests` (only items containing S with --filter)
      executes, measured on a toolchain built with -C instrument-coverage in a worktree of HEAD
      (target/coverage/tree, its own target directory: the normal build is untouched), its core
      a package pack, every lean by itself. Writes target/coverage/report.json and prints, per
      directory, the functions run and never run. --save FILE keeps the report as a baseline;
      --against FILE lists the functions the baseline ran and this run never did (what a
      landing made unreachable: the deletion list, its callers still to check) and those newly
      run. --skip-build reuses the last coverage toolchain, --skip-run the last profiles.
";

/// One function of the report: its first and last line, whether it ran, and its first line's
/// text (the key that survives edits elsewhere in its file).
#[derive(Serialize, Deserialize, Clone)]
struct Function {
    line: u32,
    end: u32,
    ran: bool,
    text: String,
}

#[derive(Serialize, Deserialize, Default)]
struct Report {
    commit: String,
    files: BTreeMap<String, Vec<Function>>,
}

/// The part of `llvm-cov export`'s JSON read: each function's count and its regions (the first
/// is the function's body: line start, column start, line end, ...).
#[derive(Deserialize)]
struct Export {
    data: Vec<ExportData>,
}

#[derive(Deserialize)]
struct ExportData {
    functions: Vec<ExportFunction>,
}

#[derive(Deserialize)]
struct ExportFunction {
    count: u64,
    filenames: Vec<String>,
    regions: Vec<Vec<u64>>,
}

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut crates: Vec<String> = Vec::new();
    let mut filters: Vec<String> = Vec::new();
    let (mut jobs, mut work_dir) = (None, None);
    let (mut skip_build, mut skip_run) = (false, false);
    let (mut save, mut against) = (None, None);
    while let Some(a) = args.next() {
        let mut value = |what: &str| args.next().ok_or_else(|| format!("{a}: {what}"));
        match a.as_str() {
            "--crate" => crates.push(value("a directory")?),
            "--filter" => filters.push(value("a substring")?),
            "--jobs" | "-j" => jobs = Some(value("a number")?),
            "--work-dir" => work_dir = Some(value("a directory")?),
            "--save" => save = Some(PathBuf::from(value("a file")?)),
            "--against" => against = Some(PathBuf::from(value("a file")?)),
            "--skip-build" => skip_build = true,
            "--skip-run" => skip_run = true,
            other => return Err(format!("coverage: unknown argument {other}\n{USAGE}")),
        }
    }
    if crates.is_empty() {
        crates.push("ports/slean-lean".into());
    }
    let root = crate::util::repo_root();
    let cov = root.join("target/coverage");
    let tree = cov.join("tree");
    let lean = tree.join("target/slean-pack-toolchain/bin/lean");
    if !skip_build {
        build(&root, &tree)?;
    }
    let profiles = cov.join("profiles");
    if !skip_run {
        let _ = std::fs::remove_dir_all(&profiles);
        std::fs::create_dir_all(&profiles).map_err(|e| format!("{}: {e}", profiles.display()))?;
        // The tree's own oracle, from the tree: the oracle checks that a toolchain was built from
        // its checkout's sources (spec 040 FR19), and the tree's build leaves files of its own.
        let log_path = cov.join("oracle.log");
        let log =
            std::fs::File::create(&log_path).map_err(|e| format!("{}: {e}", log_path.display()))?;
        let err = log.try_clone().map_err(|e| e.to_string())?;
        let mut c = Command::new(tree.join("target/xtask/xtask"));
        c.args(["oracle", "lean-tests", "--no-latest", "--rerun", "--slean"])
            .arg(&lean)
            .current_dir(&tree)
            .stdout(log)
            .stderr(err)
            .env("LLVM_PROFILE_FILE", profiles.join("lean-%8m.profraw"))
            .env(
                crate::perf::NO_SESSION_SERVER.0,
                crate::perf::NO_SESSION_SERVER.1,
            );
        if let Some(j) = &jobs {
            c.args(["-j", j]);
        }
        if let Some(w) = &work_dir {
            c.args(["--work-dir", w]);
        }
        for f in &filters {
            c.args(["--filter", f]);
        }
        // The corpus's failures are the oracle's to report: what ran is counted either way. A
        // corpus that did not run (no summary table: a refused toolchain) is no measurement.
        let s = c.status().map_err(|e| format!("oracle lean-tests: {e}"))?;
        let text = std::fs::read_to_string(&log_path).unwrap_or_default();
        let Some(table) = text.find("| mode | items") else {
            let tail: Vec<&str> = text.lines().rev().take(15).collect();
            return Err(format!(
                "coverage: oracle lean-tests ran nothing ({s}); the end of {}:\n{}",
                log_path.display(),
                tail.into_iter().rev().collect::<Vec<_>>().join("\n")
            ));
        };
        println!("coverage: oracle lean-tests ended ({s}):");
        for l in text[table..].lines().take(3) {
            println!("  {l}");
        }
    }
    let report = measure(&root, &tree, &cov, &profiles, &lean, &crates)?;
    let path = cov.join("report.json");
    let json = serde_json::to_string(&report).map_err(|e| e.to_string())?;
    std::fs::write(&path, &json).map_err(|e| format!("{}: {e}", path.display()))?;
    print_totals(&report);
    println!("coverage: {}", path.display());
    if let Some(s) = save {
        std::fs::write(&s, &json).map_err(|e| format!("{}: {e}", s.display()))?;
        println!("coverage: baseline saved as {}", s.display());
    }
    if let Some(b) = against {
        let text = std::fs::read_to_string(&b).map_err(|e| format!("{}: {e}", b.display()))?;
        let base: Report =
            serde_json::from_str(&text).map_err(|e| format!("{}: {e}", b.display()))?;
        let (gone, new) = compare(&base, &report);
        let out = cov.join("against.txt");
        let mut lines = vec![format!(
            "# against {} (at {}): {} functions ran there and never here, {} newly ran",
            b.display(),
            base.commit,
            gone.len(),
            new.len()
        )];
        lines.extend(gone.iter().map(|g| format!("never now: {g}")));
        lines.extend(new.iter().map(|n| format!("newly ran: {n}")));
        std::fs::write(&out, lines.join("\n") + "\n")
            .map_err(|e| format!("{}: {e}", out.display()))?;
        println!("{}", lines[0]);
        for g in gone.iter().take(40) {
            println!("  never now: {g}");
        }
        println!("coverage: the whole list in {}", out.display());
    }
    Ok(())
}

/// The instrumented toolchain: a worktree of HEAD (uncommitted changes are not in it), built
/// with `-C instrument-coverage` in its own target directory, then its Lean core packed.
fn build(root: &Path, tree: &Path) -> Result<(), String> {
    let git = |args: &[&str]| -> Result<(), String> {
        let s = Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
        if s.success() {
            Ok(())
        } else {
            Err(format!("git {} failed ({s})", args.join(" ")))
        }
    };
    let t = tree.to_string_lossy().to_string();
    if tree.exists() {
        let head = head_commit(root)?;
        git(&[
            "-C", &t, "checkout", "--quiet", "--detach", "--force", &head,
        ])?;
    } else {
        git(&["worktree", "add", "--quiet", "--detach", &t, "HEAD"])?;
    }
    // The Lean sources a build reads (`target/lean4`), the checkout's own.
    let lean4 = root.join("target/lean4");
    if lean4.exists() && !tree.join("target/lean4").exists() {
        std::fs::create_dir_all(tree.join("target")).map_err(|e| e.to_string())?;
        crate::util::symlink_any(&lean4, &tree.join("target/lean4"))
            .map_err(|e| format!("{}: {e}", tree.display()))?;
    }
    let flags = format!("{} -C instrument-coverage", crate::util::base_rustflags());
    for step in [
        &["xtask", "slean"][..],
        &["xtask", "slean-pack-toolchain"][..],
    ] {
        let s = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()))
            .args(step)
            .current_dir(tree)
            .env("RUSTFLAGS", &flags)
            .env("CARGO_TARGET_DIR", tree.join("target"))
            .status()
            .map_err(|e| format!("cargo {}: {e}", step.join(" ")))?;
        if !s.success() {
            return Err(format!("coverage: cargo {} failed ({s})", step.join(" ")));
        }
    }
    Ok(())
}

/// The commit checked out at `root`.
fn head_commit(root: &Path) -> Result<String, String> {
    let o = Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("git rev-parse: {e}"))?;
    if !o.status.success() {
        return Err("git rev-parse HEAD failed".into());
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

/// The LLVM tool `name` of the Rust toolchain (rustup's llvm-tools).
fn llvm_tool(root: &Path, name: &str) -> Result<PathBuf, String> {
    // The rustc beside the cargo running this (`cargo xtask`), else the one on PATH.
    let rustc_bin = std::env::var("CARGO")
        .map(|c| Path::new(&c).with_file_name("rustc"))
        .unwrap_or_else(|_| PathBuf::from("rustc"));
    let rustc = |args: &[&str]| -> Result<String, String> {
        let o = Command::new(&rustc_bin)
            .args(args)
            .current_dir(root)
            .output()
            .map_err(|e| format!("rustc: {e}"))?;
        Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
    };
    let sysroot = rustc(&["--print", "sysroot"])?;
    let host = rustc(&["-vV"])?
        .lines()
        .find_map(|l| l.strip_prefix("host: ").map(str::to_string))
        .ok_or("rustc -vV names no host")?;
    let p = Path::new(&sysroot).join(format!("lib/rustlib/{host}/bin/{name}"));
    if p.exists() {
        Ok(p)
    } else {
        Err(format!(
            "{} is missing: run `rustup component add llvm-tools`",
            p.display()
        ))
    }
}

/// The report of the profiles in `profiles`: the functions of the files under `crates` (paths
/// relative to the tree) in the binary behind `lean`.
fn measure(
    root: &Path,
    tree: &Path,
    cov: &Path,
    profiles: &Path,
    lean: &Path,
    crates: &[String],
) -> Result<Report, String> {
    let raws: Vec<PathBuf> = std::fs::read_dir(profiles)
        .map_err(|e| format!("{}: {e}", profiles.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "profraw"))
        .collect();
    if raws.is_empty() {
        return Err(format!("{}: no profiles", profiles.display()));
    }
    let merged = cov.join("lean.profdata");
    let s = Command::new(llvm_tool(root, "llvm-profdata")?)
        .args(["merge", "-sparse", "-o"])
        .arg(&merged)
        .args(&raws)
        .status()
        .map_err(|e| format!("llvm-profdata: {e}"))?;
    if !s.success() {
        return Err(format!("llvm-profdata merge failed ({s})"));
    }
    let bin = std::fs::canonicalize(lean).map_err(|e| format!("{}: {e}", lean.display()))?;
    let o = Command::new(llvm_tool(root, "llvm-cov")?)
        .args(["export", "-skip-expansions"])
        .arg(format!("-instr-profile={}", merged.display()))
        .arg(&bin)
        .output()
        .map_err(|e| format!("llvm-cov: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "llvm-cov export failed: {}",
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    let export: Export =
        serde_json::from_slice(&o.stdout).map_err(|e| format!("llvm-cov's JSON: {e}"))?;
    // The paths the binary was compiled from (the tree's real path).
    let prefix = format!(
        "{}/",
        std::fs::canonicalize(tree)
            .unwrap_or_else(|_| tree.to_path_buf())
            .display()
    );
    let mut by_file: BTreeMap<String, BTreeMap<u32, (u32, bool)>> = BTreeMap::new();
    for d in &export.data {
        for f in &d.functions {
            let (Some(file), Some(r)) = (f.filenames.first(), f.regions.first()) else {
                continue;
            };
            let Some(rel) = file.strip_prefix(&prefix) else {
                continue;
            };
            if !crates.iter().any(|c| rel.starts_with(&format!("{c}/"))) || r.len() < 6 {
                continue;
            }
            // The function's last line: the furthest end of its regions in its own file (a
            // region is `[line, column, end line, end column, count, file id, ..]`).
            let end = f
                .regions
                .iter()
                .filter(|x| x.len() >= 6 && x[5] == 0)
                .map(|x| x[2])
                .max()
                .unwrap_or(r[2]);
            // Every instantiation of a generic function is a function of its own: the function
            // ran when any did.
            let e = by_file
                .entry(rel.to_string())
                .or_default()
                .entry(r[0] as u32)
                .or_insert((end as u32, false));
            e.0 = e.0.max(end as u32);
            e.1 |= f.count > 0;
        }
    }
    let mut report = Report {
        commit: head_commit(tree)?,
        files: BTreeMap::new(),
    };
    for (rel, fns) in by_file {
        let text = std::fs::read_to_string(tree.join(&rel)).unwrap_or_default();
        let lines: Vec<&str> = text.lines().collect();
        let list = fns
            .into_iter()
            .map(|(line, (end, ran))| Function {
                line,
                end,
                ran,
                text: lines
                    .get(line.saturating_sub(1) as usize)
                    .map_or("", |l| l.trim())
                    .to_string(),
            })
            .collect();
        report.files.insert(rel, list);
    }
    Ok(report)
}

/// Per directory under each crate's `src` (its subsystem), the functions run and never run, and
/// the lines of those never run.
fn print_totals(r: &Report) {
    let mut dirs: BTreeMap<String, (usize, usize, u64)> = BTreeMap::new();
    for (file, fns) in &r.files {
        let key = match file.split_once("/src/") {
            Some((krate, rest)) => match rest.split_once('/') {
                Some((dir, _)) => format!("{krate}/{dir}"),
                None => krate.to_string(),
            },
            None => file.clone(),
        };
        let e = dirs.entry(key).or_default();
        for f in fns {
            e.0 += 1;
            if f.ran {
                e.1 += 1;
            } else {
                e.2 += u64::from(f.end.saturating_sub(f.line) + 1);
            }
        }
    }
    println!(
        "{:<40} {:>9} {:>9} {:>7} {:>12}",
        "directory", "functions", "ran", "%", "never (lines)"
    );
    for (d, (n, ran, never)) in &dirs {
        println!(
            "{d:<40} {n:>9} {ran:>9} {:>6.1}% {never:>12}",
            100.0 * *ran as f64 / (*n).max(1) as f64
        );
    }
}

/// The functions `base` ran and `now` never did, and those `now` ran and `base` never did, each
/// as `file:line: text`, matched by their file, their first line's text and, among the functions
/// of that file with the same text (closures, one-line helpers), their order.
fn compare(base: &Report, now: &Report) -> (Vec<String>, Vec<String>) {
    // Each function's key with whether it ran.
    let keyed = |fns: &[Function]| -> Vec<((String, usize), bool, u32)> {
        let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
        fns.iter()
            .map(|x| {
                let k = seen.entry(x.text.as_str()).or_default();
                let key = (x.text.clone(), *k);
                *k += 1;
                (key, x.ran, x.line)
            })
            .collect()
    };
    let mut gone = Vec::new();
    let mut new = Vec::new();
    for (f, fns) in &now.files {
        let Some(base_fns) = base.files.get(f) else {
            continue;
        };
        let base_ran: BTreeMap<(String, usize), bool> = keyed(base_fns)
            .into_iter()
            .map(|(k, ran, _)| (k, ran))
            .collect();
        for (key, ran, line) in keyed(fns) {
            match base_ran.get(&key) {
                Some(true) if !ran => gone.push(format!("{f}:{line}: {}", key.0)),
                Some(false) if ran => new.push(format!("{f}:{line}: {}", key.0)),
                _ => {}
            }
        }
    }
    (gone, new)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(line: u32, ran: bool, text: &str) -> Function {
        Function {
            line,
            end: line + 2,
            ran,
            text: text.into(),
        }
    }

    /// spec 006 FR11: against a baseline, a function the baseline ran and this run never did is
    /// listed (matched by its first line's text, its line moved), and one newly run is listed apart;
    /// a function that never ran in either, or ran in both, is in neither list, nor are two
    /// closures of one text that ran and did not run alike.
    #[test]
    fn a_function_that_stopped_running_is_on_the_deletion_list() {
        let mut base = Report::default();
        base.files.insert(
            "ports/x/src/a.rs".into(),
            vec![
                f(10, true, "fn old_path("),
                f(20, true, "fn kept("),
                f(30, false, "fn never("),
                f(40, false, "fn now_used("),
                f(50, true, ".map(|x| {"),
                f(60, false, ".map(|x| {"),
            ],
        );
        let mut now = Report::default();
        now.files.insert(
            "ports/x/src/a.rs".into(),
            vec![
                f(12, false, "fn old_path("),
                f(22, true, "fn kept("),
                f(32, false, "fn never("),
                f(42, true, "fn now_used("),
                f(52, true, ".map(|x| {"),
                f(62, false, ".map(|x| {"),
            ],
        );
        let (gone, new) = compare(&base, &now);
        assert_eq!(gone, ["ports/x/src/a.rs:12: fn old_path("]);
        assert_eq!(new, ["ports/x/src/a.rs:42: fn now_used("]);
    }
}
