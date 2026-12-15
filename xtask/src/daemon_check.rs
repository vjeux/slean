//! `cargo xtask daemon-check`: the resident daemon against cold runs (spec 030 FR12, FR16).

use crate::util::{Args, par_map, repo_root, walk};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  daemon-check [--slean BIN] [--root DIR] [--lean-path PATH] [--edits N] [--seed S]
               [--limit N] [--jobs N] [--timeout SECS] [--arg ARG]... [--keep-lines]
               <file or directory>...
      Checks the resident daemon against cold runs (spec 030 FR12, FR16): each .lean file (or
      every .lean file under a directory; --limit takes that many, evenly spread) is copied into
      a scratch tree at its path relative to --root (default: the current directory), so its
      module name is kept, then checked cold and served (SLEAN_DAEMON=1, one fresh daemon for
      the whole run), then edited --edits times (default 4) at random (seeded by --seed: blank
      lines, comments, deleted, duplicated and swapped lines, trailing comments and spaces,
      changed digits, the original text back; with --keep-lines only edits that keep every line
      break, which the daemon's fast path takes, FR18), with a cold and a served check
      after each edit. A scenario file (`tests/daemon`) is checked version by version instead,
      split at `-- daemon-check: next version` lines; a version after `-- daemon-check: next
      version, answered fast` must be answered by the fast path when SLEAN_TUNE=daemon-fast is set.
      stdout, stderr and exit codes must be byte-identical; a mismatch's texts are kept in the
      scratch tree. --lean-path sets
      LEAN_PATH (Mathlib's: `lake env printenv LEAN_PATH`). A version whose cold run exceeds
      --timeout seconds (default 120) is skipped with the rest of its file. Prints the cold and
      served times (served checks queue in the one daemon: time with --jobs 1). Each --arg is
      passed to both runs before the file (`--arg=-Dlinter.all=false`). BIN defaults to
      target/slean-toolchain/bin/lean.
";

/// A deterministic generator (splitmix64), so a seed reproduces a run.
pub(crate) struct Rng(pub(crate) u64);

impl Rng {
    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next() % n as u64) as usize
        }
    }
}

/// FNV-1a, to give each file its own edits under one seed.
/// The line between the versions of a scenario file (`tests/daemon`): a file holding it is checked
/// version by version, in order, instead of with random edits.
const NEXT_VERSION: &str = "-- daemon-check: next version\n";

/// The same line for a version that the daemon's fast path must answer (spec 030 FR18):
/// with fast answers on, a served check of it answered otherwise is a failure, so a precision the
/// fast path has is kept.
const NEXT_VERSION_FAST: &str = "-- daemon-check: next version, answered fast\n";

/// A scenario file's versions, each with whether it must be answered fast, if it is one.
fn scenario_versions(text: &str) -> Option<Vec<(String, bool)>> {
    if !text.contains(NEXT_VERSION) && !text.contains(NEXT_VERSION_FAST) {
        return None;
    }
    let mut out = Vec::new();
    let (mut rest, mut fast) = (text, false);
    loop {
        let next = [(NEXT_VERSION, false), (NEXT_VERSION_FAST, true)]
            .iter()
            .filter_map(|&(m, f)| rest.find(m).map(|at| (at, m.len(), f)))
            .min();
        match next {
            Some((at, len, f)) => {
                out.push((rest[..at].to_string(), fast));
                rest = &rest[at + len..];
                fast = f;
            }
            None => {
                out.push((rest.to_string(), fast));
                return Some(out);
            }
        }
    }
}

pub(crate) fn fnv1a(b: &[u8]) -> u64 {
    slean_hash::fnv1a(slean_hash::FNV1A_OFFSET, b)
}

/// One random edit of `text` (`original` is the file as it was); its description. With
/// `keep_lines`, only edits that keep every line break (spec 030 FR18's fast path takes only those).
fn edit(text: &str, original: &str, k: usize, keep_lines: bool, rng: &mut Rng) -> (String, String) {
    let mut lines: Vec<String> = text.split('\n').map(str::to_string).collect();
    let n = lines.len();
    let i = rng.below(n);
    let kind = if keep_lines {
        [4, 5, 6, 7, 8][rng.below(5)]
    } else {
        rng.below(9)
    };
    let desc = match kind {
        0 => {
            lines.insert(i, String::new());
            format!("blank line at line {}", i + 1)
        }
        1 => {
            lines.insert(i, format!("-- daemon-check edit {k}"));
            format!("comment at line {}", i + 1)
        }
        2 if n > 1 => {
            lines.remove(i);
            format!("deleted line {}", i + 1)
        }
        3 => {
            let l = lines[i].clone();
            lines.insert(i, l);
            format!("duplicated line {}", i + 1)
        }
        4 if i + 1 < n => {
            lines.swap(i, i + 1);
            format!("swapped lines {} and {}", i + 1, i + 2)
        }
        5 => {
            lines[i].push_str(&format!(" -- daemon-check edit {k}"));
            format!("trailing comment on line {}", i + 1)
        }
        6 => match lines[i].find(|c: char| c.is_ascii_digit()) {
            Some(at) => {
                let d = lines[i].as_bytes()[at] - b'0';
                let next = char::from(b'0' + (d + 1) % 10);
                lines[i].replace_range(at..at + 1, &next.to_string());
                format!("changed a digit on line {}", i + 1)
            }
            None => {
                lines[i].push(' ');
                format!("trailing space on line {}", i + 1)
            }
        },
        7 => {
            lines[i].push(' ');
            format!("trailing space on line {}", i + 1)
        }
        _ => return (original.to_string(), "the original text back".into()),
    };
    (lines.join("\n"), desc)
}

/// What one run printed and how it exited.
#[derive(PartialEq)]
pub(crate) struct Outcome {
    pub(crate) stdout: Vec<u8>,
    pub(crate) stderr: Vec<u8>,
    pub(crate) code: Option<i32>,
}

pub(crate) fn run(
    bin: &Path,
    dir: &Path,
    lean_args: &[String],
    file: &str,
    env: &[(String, String)],
    served: bool,
    timeout: Duration,
) -> Result<(Outcome, Duration), String> {
    let mut cmd = Command::new(bin);
    cmd.args(lean_args)
        .arg(file)
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env_remove("SLEAN_DAEMON");
    for (k, v) in env {
        cmd.env(k, v);
    }
    if served {
        cmd.env("SLEAN_DAEMON", "1");
    }
    let t = Instant::now();
    let child = cmd.spawn().map_err(|e| format!("{}: {e}", bin.display()))?;
    let pid = child.id();
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(child.wait_with_output());
    });
    match rx.recv_timeout(timeout) {
        Ok(Ok(out)) => Ok((
            Outcome {
                stdout: without_addresses(&out.stdout),
                stderr: without_addresses(&out.stderr),
                code: out.status.code(),
            },
            t.elapsed(),
        )),
        Ok(Err(e)) => Err(e.to_string()),
        Err(_) => {
            let _ = Command::new("kill").arg("-9").arg(pid.to_string()).status();
            Err(format!("timed out after {} s", timeout.as_secs()))
        }
    }
}

/// An output with the addresses of backtrace lines masked (`lean(+0x1a4bb436) [0x55e9b2273436]`,
/// `lean(f+0x39) [0x559c32765b99]`: a panic's report): they differ between processes (address
/// space layout randomization).
fn without_addresses(out: &[u8]) -> Vec<u8> {
    let text = String::from_utf8_lossy(out);
    let mut s = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let body = line.trim_end_matches('\n');
        match body.rfind(" [0x") {
            Some(i) if body.contains("+0x") && body.ends_with(']') => {
                s.push_str(&body[..i]);
                s.push_str(" [0x\u{2026}]");
                s.push_str(&line[body.len()..]);
            }
            _ => s.push_str(line),
        }
    }
    s.into_bytes()
}

/// The first line where two outputs differ, for the report.
pub(crate) fn first_difference(a: &[u8], b: &[u8]) -> String {
    let (a, b) = (String::from_utf8_lossy(a), String::from_utf8_lossy(b));
    for (i, (x, y)) in a.lines().zip(b.lines()).enumerate() {
        if x != y {
            return format!("line {}: cold {x:?} / served {y:?}", i + 1);
        }
    }
    format!(
        "cold has {} lines, served {}",
        a.lines().count(),
        b.lines().count()
    )
}

struct FileReport {
    versions: usize,
    mismatches: Vec<String>,
    skipped: Option<String>,
    cold: Duration,
    served: Duration,
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(
        args,
        &[
            "slean",
            "root",
            "lean-path",
            "edits",
            "seed",
            "limit",
            "jobs",
            "timeout",
            "arg",
            "modules",
            "runs",
            "reference",
        ],
    )?;
    if args.has("lake") {
        args.check(&["lake", "slean", "modules", "runs", "custom", "reference"])?;
        if args.has("custom") {
            return crate::daemon_check_lake::run_custom(&args);
        }
        return crate::daemon_check_lake::run(&args);
    }
    args.check(&[
        "arg",
        "keep-lines",
        "slean",
        "root",
        "lean-path",
        "edits",
        "seed",
        "limit",
        "jobs",
        "timeout",
    ])?;
    let num = |name: &str, default: u64| -> Result<u64, String> {
        args.value(name)
            .map(|v| v.parse::<u64>().map_err(|_| format!("--{name}: {v}")))
            .unwrap_or(Ok(default))
    };
    let bin = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lean"));
    let bin = std::fs::canonicalize(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let root = args.value("root").map_or(cwd.clone(), |r| cwd.join(r));
    let root = std::fs::canonicalize(&root).map_err(|e| format!("{}: {e}", root.display()))?;
    let edits = num("edits", 4)? as usize;
    let seed = num("seed", 1)?;
    let limit = num("limit", 0)? as usize;
    let timeout = Duration::from_secs(num("timeout", 120)?);
    let jobs = crate::util::jobs(&args);
    let keep_lines = args.has("keep-lines");
    // `--arg` options go before the file (the daemon serves `-D`, `-E`, `--json`, `-q`).
    let lean_args: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "arg")
        .filter_map(|(_, v)| v.clone())
        .collect();
    // The files, relative to the root.
    let mut files: Vec<PathBuf> = Vec::new();
    for p in &args.positional {
        let p = root.join(p);
        if p.is_dir() {
            let mut found = Vec::new();
            walk(&p, &mut found);
            let mut found: Vec<PathBuf> = found
                .into_iter()
                .filter(|f| f.extension().is_some_and(|e| e == "lean"))
                .collect();
            found.sort();
            if limit > 0 && found.len() > limit {
                let step = found.len() as f64 / limit as f64;
                found = (0..limit)
                    .map(|i| found[(i as f64 * step) as usize].clone())
                    .collect();
            }
            files.extend(found);
        } else {
            files.push(p);
        }
    }
    let files: Vec<PathBuf> = files
        .into_iter()
        .map(|f| {
            f.strip_prefix(&root)
                .map(Path::to_path_buf)
                .map_err(|_| format!("{} is not under --root {}", f.display(), root.display()))
        })
        .collect::<Result<_, _>>()?;
    if files.is_empty() {
        return Err("no .lean files".into());
    }
    let scratch = std::env::temp_dir().join(format!("slean-daemon-check-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(scratch.join("sockets")).map_err(|e| e.to_string())?;
    let mut env: Vec<(String, String)> = vec![
        (
            "SLEAN_TUNE".into(),
            crate::util::list_env(
                "SLEAN_TUNE",
                &[
                    format!("daemon-dir={}", scratch.join("sockets").display()),
                    "daemon-idle-secs=3600".into(),
                    // A daemon per import set: as many as the jobs check at once, so none stops
                    // another's.
                    format!("daemon-max={}", jobs * 2),
                ],
            ),
        ),
        (
            "SLEAN_LOG".into(),
            crate::util::list_env(
                "SLEAN_LOG",
                &[format!("daemon={}", scratch.join("checks.jsonl").display())],
            ),
        ),
    ];
    if let Some(lp) = args.value("lean-path") {
        env.push(("LEAN_PATH".into(), lp.to_string()));
    }
    eprintln!(
        "daemon-check: {} files, {edits} edits each, seed {seed}, {jobs} jobs, scratch {}",
        files.len(),
        scratch.display()
    );
    // spec 030 FR18: whether the check expects the daemons to answer fast (`SLEAN_TUNE=daemon-fast=
    // full` or `deferred`, inherited by them).
    let fast_mode =
        slean_config::tune::<String>("daemon-fast").is_some_and(|v| v == "full" || v == "deferred");
    let done = Mutex::new(0usize);
    let reports = par_map(&files, jobs, |rel| {
        let mut report = FileReport {
            versions: 0,
            mismatches: Vec::new(),
            skipped: None,
            cold: Duration::ZERO,
            served: Duration::ZERO,
        };
        let mut check = || -> Result<(), String> {
            let original = std::fs::read_to_string(root.join(rel))
                .map_err(|e| format!("{}: {e}", rel.display()))?;
            let dest = scratch.join("tree").join(rel);
            std::fs::create_dir_all(dest.parent().unwrap()).map_err(|e| e.to_string())?;
            let arg = Path::new("tree").join(rel).display().to_string();
            // Each file gets its own edits, reproducible from the seed and its path.
            let mut rng = Rng(seed ^ fnv1a(rel.to_string_lossy().as_bytes()));
            let scenario = scenario_versions(&original);
            let mut text = scenario
                .as_ref()
                .map_or(original.clone(), |v| v[0].0.clone());
            let mut desc = "the original text".to_string();
            let count = scenario.as_ref().map_or(edits, |v| v.len() - 1);
            for k in 0..=count {
                if let Some(v) = &scenario {
                    text = v[k].0.clone();
                    desc = format!("scenario version {k}");
                } else if k > 0 {
                    (text, desc) = edit(&text, &original, k, keep_lines, &mut rng);
                }
                std::fs::write(&dest, &text).map_err(|e| e.to_string())?;
                let (cold, tc) = run(&bin, &scratch, &lean_args, &arg, &env, false, timeout)
                    .map_err(|e| format!("cold run of version {k} ({desc}): {e}"))?;
                let (served, ts) = run(&bin, &scratch, &lean_args, &arg, &env, true, timeout)
                    .map_err(|e| format!("served run of version {k} ({desc}): {e}"))?;
                report.versions += 1;
                report.cold += tc;
                report.served += ts;
                // spec 030 FR18: a scenario version marked to be answered fast, with fast answers on.
                let must_be_fast = scenario.as_ref().is_some_and(|v| v[k].1) && fast_mode;
                if must_be_fast && cold == served {
                    let log =
                        std::fs::read_to_string(scratch.join("checks.jsonl")).unwrap_or_default();
                    let line = log.lines().rev().find(|l| l.contains(&arg)).unwrap_or("");
                    if !line.contains("\"start\":\"fast\"") {
                        report.mismatches.push(format!(
                            "{} version {k} ({desc}): not answered fast: {line}",
                            rel.display()
                        ));
                    }
                }
                if cold != served {
                    let what = if cold.code != served.code {
                        format!("exit code cold {:?} / served {:?}", cold.code, served.code)
                    } else if cold.stdout != served.stdout {
                        format!("stdout {}", first_difference(&cold.stdout, &served.stdout))
                    } else {
                        format!("stderr {}", first_difference(&cold.stderr, &served.stderr))
                    };
                    let keep = scratch
                        .join("mismatches")
                        .join(rel)
                        .with_extension(format!("{k}.lean"));
                    let _ = std::fs::create_dir_all(keep.parent().unwrap());
                    let _ = std::fs::write(&keep, &text);
                    report.mismatches.push(format!(
                        "{} version {k} ({desc}): {what} (text: {})",
                        rel.display(),
                        keep.display()
                    ));
                }
            }
            Ok(())
        };
        if let Err(e) = check() {
            report.skipped = Some(format!("{}: {e}", rel.display()));
        }
        let mut d = done.lock().unwrap();
        *d += 1;
        if *d % 25 == 0 {
            eprintln!("daemon-check: {} of {} files", *d, files.len());
        }
        report
    });
    // Stop this run's daemon.
    let _ = Command::new(&bin)
        .args(["daemon", "--stop"])
        .envs(env.iter().map(|(k, v)| (k, v)))
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status();
    let versions: usize = reports.iter().map(|r| r.versions).sum();
    let cold: Duration = reports.iter().map(|r| r.cold).sum();
    let served: Duration = reports.iter().map(|r| r.served).sum();
    let mismatches: Vec<&String> = reports.iter().flat_map(|r| &r.mismatches).collect();
    let skipped: Vec<&String> = reports.iter().filter_map(|r| r.skipped.as_ref()).collect();
    for s in &skipped {
        println!("skipped: {s}");
    }
    for m in &mismatches {
        println!("MISMATCH: {m}");
    }
    // spec 030 FR18: fast answers (the fast path), and those their full runs contradicted
    // (the daemons log them).
    let fast = std::fs::read_to_string(scratch.join("checks.jsonl"))
        .map(|s| {
            s.lines()
                .filter(|l| l.contains("\"start\":\"fast\""))
                .count()
        })
        .unwrap_or(0);
    let mut contradicted = Vec::new();
    for entry in std::fs::read_dir(scratch.join("sockets"))
        .into_iter()
        .flatten()
        .flatten()
    {
        if entry.path().extension().is_some_and(|e| e == "log") {
            let log = std::fs::read_to_string(entry.path()).unwrap_or_default();
            contradicted.extend(
                log.lines()
                    .filter(|l| l.contains("differed from its full run"))
                    .map(str::to_string),
            );
        }
    }
    for c in &contradicted {
        println!("FAST ANSWER CONTRADICTED: {c}");
    }
    if fast > 0 || !contradicted.is_empty() {
        println!(
            "daemon-check: {fast} fast answers, {} contradicted by their full runs",
            contradicted.len()
        );
    }
    println!(
        "daemon-check: {} files, {versions} versions checked cold and served, {} mismatches, {} \
         files skipped; cold {:.1} s, served {:.1} s in total",
        files.len(),
        mismatches.len(),
        skipped.len(),
        cold.as_secs_f64(),
        served.as_secs_f64()
    );
    if mismatches.is_empty() && contradicted.is_empty() {
        let _ = std::fs::remove_dir_all(scratch.join("tree"));
        Ok(())
    } else if mismatches.is_empty() {
        Err(format!(
            "{} fast answers contradicted by their full runs",
            contradicted.len()
        ))
    } else {
        Err(format!(
            "{} served checks differ from cold runs",
            mismatches.len()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 030 FR12: backtrace addresses, which differ between processes, are masked before the
    /// outputs are compared.
    #[test]
    fn backtrace_addresses_are_masked() {
        let a = b"PANIC at f\nbacktrace:\n/t/lean(+0x1a4bb436) [0x55e9b2273436]\nok [0x1]\n";
        let b = b"PANIC at f\nbacktrace:\n/t/lean(+0x1a4bb436) [0x5596ab501436]\nok [0x1]\n";
        let c = b"/t/lean(lean_panic_fn_borrowed+0x39) [0x56441039bb99]\n";
        let d = b"/t/lean(lean_panic_fn_borrowed+0x39) [0x559c32765b99]\n";
        assert_eq!(without_addresses(c), without_addresses(d));
        assert_eq!(without_addresses(a), without_addresses(b));
        assert!(
            String::from_utf8(without_addresses(a))
                .unwrap()
                .ends_with("ok [0x1]\n")
        );
    }

    /// spec 030 FR12, FR18: a scenario file (`tests/daemon`) is checked version by version, split at
    /// its marker lines; other files get random edits.
    #[test]
    fn scenario_files_split_into_versions() {
        let text = format!(
            "def a := 1\n{NEXT_VERSION}def a := 2\n{NEXT_VERSION_FAST}def a := 3\n{NEXT_VERSION}"
        );
        assert_eq!(
            scenario_versions(&text),
            Some(vec![
                ("def a := 1\n".into(), false),
                ("def a := 2\n".into(), false),
                ("def a := 3\n".into(), true),
                (String::new(), false)
            ])
        );
        assert_eq!(scenario_versions("def a := 1\n-- daemon-check\n"), None);
    }

    /// spec 030 FR12: the edits are reproducible from the seed and stay within the text's lines.
    #[test]
    fn edits_are_reproducible() {
        let text = "import Lean\n\ntheorem a : 1 = 1 := rfl\n#check a\n";
        let run = |seed| {
            let mut rng = Rng(seed);
            let mut t = text.to_string();
            let mut out = Vec::new();
            for k in 1..=20 {
                let (next, desc) = edit(&t, text, k, false, &mut rng);
                t = next;
                out.push((t.clone(), desc));
            }
            out
        };
        assert!(run(7) == run(7));
        assert!(run(7) != run(8));
        // Every kind of edit shows up over a run.
        let descs: Vec<String> = run(7).into_iter().chain(run(9)).map(|(_, d)| d).collect();
        for kind in [
            "blank line",
            "comment",
            "deleted",
            "duplicated",
            "swapped",
            "trailing",
            "digit",
            "original",
        ] {
            assert!(descs.iter().any(|d| d.contains(kind)), "{kind}: {descs:?}");
        }
        // spec 030 FR18: `--keep-lines` edits keep every line break.
        let mut rng = Rng(11);
        let mut t = text.to_string();
        for k in 1..=40 {
            t = edit(&t, text, k, true, &mut rng).0;
            assert_eq!(t.matches('\n').count(), text.matches('\n').count());
        }
    }
}
