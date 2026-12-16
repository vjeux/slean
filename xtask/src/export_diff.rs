//! `cargo xtask export-diff` (spec 014 FR11): slean's `leanexport` against the reference's,
//! byte for byte. Each case (modules, flags, constants) runs through both binaries, each with its
//! own toolchain first on `PATH` (`leanexport` finds its sysroot through `lean`); their stdout
//! (the export) and stderr (panics) are compared, and each side's wall time and peak memory are
//! reported.

use crate::util::Args;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  export-diff [--slean <leanexport>] [--slean-prefix 'ARGS…'] [--reference <leanexport>] [--case 'ARGS…']... [--mathlib] [--out DIR]
      spec 014 FR11: runs slean's leanexport (default target/slean-toolchain/bin/leanexport) and
      the reference's (default elan's v4.36.0) on each case and compares their outputs byte for
      byte (stdout, the export, and stderr, its panics), with each side's wall time and peak
      memory. --slean-prefix: arguments before each case's on the slean side (`--slean
      target/slean-toolchain/bin/lean --slean-prefix export` compares `slean export`, which finds
      modules through LEAN_PATH). A case is leanexport's arguments (`--case '--export-mdata Init'`); without --case,
      the default cases: Init, Std and Lean, each flag, chosen constants, missing constants with
      and without --ignore-missing, and with --mathlib (LEAN_PATH holding Mathlib's build)
      Mathlib.Topology.Basic plain and with --export-mdata. Fails on any difference.
";

/// The default cases: every flag, chosen constants, and the panic of a missing constant.
const CASES: &[&str] = &[
    "Init",
    "Std",
    "Lean",
    "--export-mdata Init",
    "--export-unsafe Std",
    "--export-mdata --export-unsafe Lean -- Lean.Elab.Command.elabCommand Lean.Meta.whnf Lean.Expr.instantiate",
    "--ignore-missing Init -- Nat.add Nat.nonexistent_thing List.map",
    "Init -- Nat.add Nat.nonexistent_thing",
];

/// The cases that need Mathlib (`--mathlib`).
const MATHLIB_CASES: &[&str] = &[
    "Mathlib.Topology.Basic",
    "--export-mdata Mathlib.Topology.Basic",
];

/// One side's run of a case.
struct Run {
    stdout: PathBuf,
    stderr: Vec<u8>,
    status: std::process::ExitStatus,
    wall: Duration,
    /// Peak resident memory (`VmHWM`), in KiB, as last read before the process exited.
    peak_kib: u64,
    /// Peak anonymous resident memory (`RssAnon`, the heap without the mapped `.olean` files),
    /// in KiB, the largest of its samples (every 20 ms).
    peak_anon_kib: u64,
}

/// A `/proc/<pid>/status` field, in KiB.
fn status_kib(pid: u32, field: &str) -> Option<u64> {
    let s = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let l = s.lines().find(|l| l.starts_with(field))?;
    l.split_whitespace().nth(1)?.parse().ok()
}

/// Runs `bin` with `args`, its directory first on `PATH`, stdout to `out`.
fn run(bin: &Path, args: &[&str], out: &Path) -> Result<Run, String> {
    let dir = bin.parent().ok_or("a binary has a directory")?;
    let path = format!(
        "{}:{}",
        dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let stdout = std::fs::File::create(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let start = Instant::now();
    let mut child = Command::new(bin)
        .args(args)
        .env("PATH", path)
        .env("LEAN_BACKTRACE", "0")
        .stdout(stdout)
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{}: {e}", bin.display()))?;
    let mut err_pipe = child.stderr.take().ok_or("stderr is piped")?;
    let err_reader = std::thread::spawn(move || {
        let mut v = Vec::new();
        let _ = err_pipe.read_to_end(&mut v);
        v
    });
    let pid = child.id();
    let (mut peak, mut peak_anon) = (0, 0);
    let status = loop {
        if let Some(st) = child.try_wait().map_err(|e| e.to_string())? {
            break st;
        }
        if let Some(h) = status_kib(pid, "VmHWM:") {
            peak = peak.max(h);
        }
        if let Some(a) = status_kib(pid, "RssAnon:") {
            peak_anon = peak_anon.max(a);
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let wall = start.elapsed();
    let stderr = err_reader
        .join()
        .map_err(|_| "the stderr reader panicked")?;
    Ok(Run {
        stdout: out.to_path_buf(),
        stderr,
        status,
        wall,
        peak_kib: peak,
        peak_anon_kib: peak_anon,
    })
}

/// The first difference between files `a` and `b`: its byte offset and line number (1-based),
/// and each side's line there; `None` if they are equal.
fn first_difference(a: &Path, b: &Path) -> Result<Option<(u64, u64, String, String)>, String> {
    let open = |p: &Path| std::fs::File::open(p).map_err(|e| format!("{}: {e}", p.display()));
    let (mut fa, mut fb) = (
        std::io::BufReader::with_capacity(1 << 20, open(a)?),
        std::io::BufReader::with_capacity(1 << 20, open(b)?),
    );
    let (mut off, mut line) = (0u64, 1u64);
    let mut la: Vec<u8> = Vec::new();
    let mut lb: Vec<u8> = Vec::new();
    loop {
        use std::io::BufRead;
        la.clear();
        lb.clear();
        let na = fa.read_until(b'\n', &mut la).map_err(|e| e.to_string())?;
        let nb = fb.read_until(b'\n', &mut lb).map_err(|e| e.to_string())?;
        if na == 0 && nb == 0 {
            return Ok(None);
        }
        if la != lb {
            let at = la.iter().zip(&lb).position(|(x, y)| x != y);
            let at = at.unwrap_or(la.len().min(lb.len())) as u64;
            let show = |v: &[u8]| String::from_utf8_lossy(&v[..v.len().min(400)]).into_owned();
            return Ok(Some((off + at, line, show(&la), show(&lb))));
        }
        off += na as u64;
        line += 1;
    }
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "reference", "case", "out", "slean-prefix"])?;
    args.check(&[
        "slean",
        "reference",
        "case",
        "out",
        "mathlib",
        "slean-prefix",
    ])?;
    let root = crate::util::repo_root();
    let slean = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-toolchain/bin/leanexport"));
    let reference = args
        .value("reference")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var("HOME").unwrap_or_default())
                .join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/leanexport")
        });
    let out = args.value("out").map(PathBuf::from).unwrap_or_else(|| {
        std::env::temp_dir().join(format!("slean-export-diff-{}", std::process::id()))
    });
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let given: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "case")
        .filter_map(|(_, v)| v.clone())
        .collect();
    let mut cases: Vec<String> = if given.is_empty() {
        CASES.iter().map(|c| c.to_string()).collect()
    } else {
        given
    };
    if args.has("mathlib") {
        cases.extend(MATHLIB_CASES.iter().map(|c| c.to_string()));
    }
    println!(
        "export-diff: {} cases, {} vs {}",
        cases.len(),
        reference.display(),
        slean.display()
    );
    let mut differ = 0;
    for (i, case) in cases.iter().enumerate() {
        let a: Vec<&str> = case.split_whitespace().collect();
        let r = run(&reference, &a, &out.join(format!("{i}.reference.ndjson")))?;
        let prefix: Vec<&str> = args
            .value("slean-prefix")
            .map(|p| p.split_whitespace().collect())
            .unwrap_or_default();
        let sa: Vec<&str> = prefix.iter().chain(&a).copied().collect();
        let s = run(&slean, &sa, &out.join(format!("{i}.slean.ndjson")))?;
        let mut problems = Vec::new();
        if r.status.code() != s.status.code() {
            problems.push(format!(
                "exit {:?} vs {:?}",
                r.status.code(),
                s.status.code()
            ));
        }
        if r.stderr != s.stderr {
            problems.push(format!(
                "stderr differs:\n--- reference\n{}\n--- slean\n{}",
                String::from_utf8_lossy(&r.stderr),
                String::from_utf8_lossy(&s.stderr)
            ));
        }
        if let Some((off, line, x, y)) = first_difference(&r.stdout, &s.stdout)? {
            problems.push(format!(
                "stdout differs at byte {off} (line {line}):\n--- reference\n{x}\n--- slean\n{y}"
            ));
        }
        let size = std::fs::metadata(&r.stdout).map(|m| m.len()).unwrap_or(0);
        println!(
            "{case}: {} ({size} bytes); reference {:.2} s, peak {} MiB ({} MiB anonymous); slean {:.2} s, peak {} MiB ({} MiB anonymous)",
            if problems.is_empty() {
                "identical"
            } else {
                "DIFFER"
            },
            r.wall.as_secs_f64(),
            r.peak_kib / 1024,
            r.peak_anon_kib / 1024,
            s.wall.as_secs_f64(),
            s.peak_kib / 1024,
            s.peak_anon_kib / 1024,
        );
        for p in &problems {
            println!("  {p}");
        }
        if problems.is_empty() {
            let _ = std::fs::remove_file(&r.stdout);
            let _ = std::fs::remove_file(&s.stdout);
        } else {
            differ += 1;
        }
    }
    println!(
        "export-diff: {} cases, {} identical, {differ} differ",
        cases.len(),
        cases.len() - differ
    );
    if differ > 0 {
        return Err(format!(
            "export-diff: {differ} differ (outputs kept under {})",
            out.display()
        ));
    }
    Ok(())
}
