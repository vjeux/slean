//! `cargo xtask elab-shadow` (spec 027 FR37): Stage 4c's differential shadow over a corpus. The
//! shadow toolchain (`cargo xtask slean --elab-shadow`) elaborates every term the native
//! elaborator answers again with the ported one and reports each difference on standard error;
//! this runs it over slean's tests and the stdlib's `Init` and `Std` sources, each file in its own
//! process (no session server, no caches, so every term is elaborated here), and sums up what the
//! runs report.

use slean_oracle::process::{Exit, Spec, run_split};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

pub const USAGE: &str = "  elab-shadow [--lean BIN] [--jobs N] [PATH ...]
      spec 027 FR37: Stage 4c's differential shadow over the .lean files under PATHs (default:
      tests/lean, stdlib/src/Init and stdlib/src/Std) with BIN (default
      target/slean-shadow-toolchain/bin/lean, `cargo xtask slean --elab-shadow`), N at once
      (default: the CPUs), each in its own process without the session server and caches:
      stdlib's with `--root=stdlib/src`, the others from a copy of their directory under
      target/elab-shadow. Prints the native answers compared, the differences per part and the
      exit codes; target/elab-shadow/report.txt has every difference, by file.
";

/// Each file's limit.
const LIMIT: Duration = Duration::from_secs(300);

/// One file to elaborate: its name in the report, and how.
struct Item {
    name: String,
    cwd: PathBuf,
    args: Vec<String>,
}

/// The `.lean` files under `dir`, sorted.
fn lean_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            lean_files(&p, out);
        } else if p.extension().is_some_and(|e| e == "lean") {
            out.push(p);
        }
    }
}

/// The items for `path`: stdlib's sources elaborated in place with their root, any other
/// directory's files from a copy of it under `scratch` (tests write files beside themselves).
fn items(root: &Path, scratch: &Path, path: &Path) -> Result<Vec<Item>, String> {
    let stdlib = root.join("stdlib/src");
    let mut files = Vec::new();
    if path.is_file() {
        files.push(path.to_path_buf());
    } else {
        lean_files(path, &mut files);
    }
    if path.starts_with(&stdlib) {
        return Ok(files
            .into_iter()
            .map(|f| Item {
                name: f.strip_prefix(root).unwrap_or(&f).display().to_string(),
                cwd: scratch.to_path_buf(),
                args: vec![
                    format!("--root={}", stdlib.display()),
                    f.display().to_string(),
                ],
            })
            .collect());
    }
    let base = if path.is_file() {
        path.parent().unwrap_or(path).to_path_buf()
    } else {
        path.to_path_buf()
    };
    let rel = base.strip_prefix(root).unwrap_or(&base);
    let copy = scratch.join("tree").join(rel);
    slean_oracle::fetch::copy_tree(&base, &copy, &[])?;
    Ok(files
        .into_iter()
        .map(|f| {
            let in_copy = copy.join(f.strip_prefix(&base).unwrap_or(&f));
            Item {
                name: f.strip_prefix(root).unwrap_or(&f).display().to_string(),
                cwd: in_copy.parent().unwrap_or(&copy).to_path_buf(),
                args: vec![
                    in_copy
                        .file_name()
                        .map(|n| n.to_string_lossy().into_owned())
                        .unwrap_or_default(),
                ],
            }
        })
        .collect())
}

/// What one file's run reported: native answers compared, differences by part, its exit.
#[derive(Default)]
struct Tally {
    compared: usize,
    parts: BTreeMap<String, usize>,
    exits: BTreeMap<String, usize>,
    files_with_differences: usize,
}

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let mut lean = root.join("target/slean-shadow-toolchain/bin/lean");
    let mut jobs = std::thread::available_parallelism().map_or(8, |n| n.get());
    let mut paths: Vec<PathBuf> = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean" => lean = PathBuf::from(args.next().ok_or("--lean: a path")?),
            "--jobs" => {
                jobs = args
                    .next()
                    .and_then(|n| n.parse().ok())
                    .filter(|&n| n > 0)
                    .ok_or("--jobs: a positive number")?
            }
            other if other.starts_with("--") => {
                return Err(format!("elab-shadow: unknown argument {other}\n{USAGE}"));
            }
            other => paths.push(std::fs::canonicalize(other).map_err(|e| format!("{other}: {e}"))?),
        }
    }
    if !lean.is_file() {
        return Err(format!(
            "elab-shadow: {} is missing: run `cargo xtask slean --elab-shadow` first",
            lean.display()
        ));
    }
    if paths.is_empty() {
        paths = ["tests/lean", "stdlib/src/Init", "stdlib/src/Std"]
            .iter()
            .map(|p| root.join(p))
            .collect();
    }
    let scratch = root.join("target/elab-shadow");
    if scratch.exists() {
        std::fs::remove_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    }
    let logs = scratch.join("logs");
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let mut all = Vec::new();
    for p in &paths {
        all.extend(items(&root, &scratch, p)?);
    }
    eprintln!(
        "elab-shadow: {} files with {} ({jobs} at once)",
        all.len(),
        lean.display()
    );
    let next = AtomicUsize::new(0);
    let tally = Mutex::new(Tally::default());
    let report = Mutex::new(BTreeMap::<usize, String>::new());
    std::thread::scope(|s| {
        for _ in 0..jobs.min(all.len().max(1)) {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = all.get(i) else { break };
                    let out = logs.join(format!("{i}.out"));
                    let err = logs.join(format!("{i}.err"));
                    let spec = Spec::new(&lean, &item.cwd)
                        .args(&item.args)
                        .timeout(LIMIT)
                        .env("SLEAN_INTERNAL_NO_SESSION_SERVER", "1")
                        .env("SLEAN_PROOF_CACHE", "0")
                        .env("SLEAN_CDN", "0")
                        .env("SLEAN_LAKE_SHARE", "0")
                        .env("SLEAN_LOG", "elab-shadow");
                    let exit = match run_split(&spec, &out, &err) {
                        Ok(o) => match o.exit {
                            Exit::Code(c) => format!("exit {c}"),
                            e => e.to_string(),
                        },
                        Err(e) => format!("not run: {e}"),
                    };
                    let text = std::fs::read_to_string(&err).unwrap_or_default();
                    let mut compared = 0;
                    let mut parts: BTreeMap<String, usize> = BTreeMap::new();
                    let mut lines = String::new();
                    for line in text.lines() {
                        if line.starts_with("compared ") {
                            compared += 1;
                        } else if let Some(rest) = line.strip_prefix("elab-shadow: MISMATCH ") {
                            let part = rest.split(" at ").next().unwrap_or(rest);
                            *parts.entry(part.to_string()).or_default() += 1;
                            lines.push_str(line);
                            lines.push('\n');
                        }
                    }
                    let mut t = tally.lock().unwrap_or_else(|e| e.into_inner());
                    t.compared += compared;
                    *t.exits.entry(exit.clone()).or_default() += 1;
                    if !parts.is_empty() {
                        t.files_with_differences += 1;
                    }
                    for (p, n) in parts {
                        *t.parts.entry(p).or_default() += n;
                    }
                    drop(t);
                    if !lines.is_empty() || exit != "exit 0" && exit != "exit 1" {
                        report
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .insert(i, format!("## {} ({exit})\n{lines}", item.name));
                    }
                }
            });
        }
    });
    let t = tally.into_inner().unwrap_or_else(|e| e.into_inner());
    let report_file = scratch.join("report.txt");
    let body: String = report
        .into_inner()
        .unwrap_or_else(|e| e.into_inner())
        .into_values()
        .collect();
    std::fs::write(&report_file, body).map_err(|e| format!("{}: {e}", report_file.display()))?;
    println!(
        "elab-shadow: {} native answers compared in {} files; {} files with differences",
        t.compared,
        all.len(),
        t.files_with_differences
    );
    for (part, n) in &t.parts {
        println!("  {n:>6}  {part}");
    }
    let exits: Vec<String> = t.exits.iter().map(|(e, n)| format!("{n} {e}")).collect();
    println!("  exits: {}", exits.join(", "));
    println!("  report: {}", report_file.display());
    Ok(())
}
