//! spec 044 FR31: `cargo xtask session-stress`: a parallel `lake build`, whose modules run as
//! in-process sessions many at a time, builds what each module built alone builds. The package's
//! modules register simp attributes in their initializers and import them in different sets and
//! orders, so that its sessions number their registries differently; their proofs use those
//! attributes, core tactics and injected exceptions. The package is built module by module, a
//! `lake` process each (one session per process), then [`ROUNDS`] times in one `lake build` each
//! with `LEAN_NUM_THREADS` modules at once and the targets in another order each round: every
//! module must build every time, and its outputs must be the same bytes in every build (its parts,
//! from the pack holding it or its part files, and its `.c`). A session reading another session's
//! state fails it: the version branches' sessions that lost spec 044 FR3's registry guards
//! (v4.34.1-slean.1.7.0) left a later session's own simp set empty, and a module that passed alone
//! failed ("`simp` made no progress").

use slean_base::names::Name;
use slean_base::part::Part;
use slean_oracle::process::{self, Exit, Spec};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  session-stress [--lake LAKE] [--attrs K] [--uses J] [--threads T] [--rounds R] [--no-solo]
                 [--tsan [--tsan-toolchain BIN]]
      spec 044 FR31: generates a package of K modules that each register a simp attribute, K that
      tag lemmas with them and K x J that import 1 to 3 of those in different sets and orders and
      prove with them, core tactics and injected exceptions (default K 8, J 16: 144 modules). It
      builds the package module by module, a `lake` process each (unless --no-solo), then R times
      (default 3) in one `lake build` each with LEAN_NUM_THREADS=T (default 48) and the targets in
      another order each round, from a clean build and cache directory each time. Fails unless
      every module builds every time and its outputs (its parts' bytes, from the pack holding it or
      its part files, and its .c) are identical across all builds. LAKE defaults to target/slean-toolchain/bin/lake
      (`cargo xtask slean`).
      --tsan: under ThreadSanitizer. Builds `slean` with `-Zsanitizer=thread` and `-Zbuild-std`
      (nightly-2026-12-21 with rust-src: `cargo +nightly-2026-12-21`, or the cargo and rustc of
      BIN, also read from SLEAN_TSAN_TOOLCHAIN) into target/tsan, puts it in place of `lean` in a
      copy of target/slean-toolchain, and runs the parallel rounds (default 2, no solo pass) with
      SLEAN_JIT=0 and xtask/session-stress.tsan.supp, then `leanchecker` on a module of the library's
      own pack; fails on any report it does not suppress.
";

/// The parallel builds of the package.
const ROUNDS: usize = 3;

/// The package's shape: `attrs` attribute modules (and as many lemma modules) and `uses` modules
/// importing them per attribute.
#[derive(Clone, Copy, Debug)]
struct Shape {
    attrs: usize,
    uses: usize,
}

/// A module of the package: its name (under `Stress.`) and its source.
struct Module {
    name: String,
    source: String,
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(
        args,
        &[
            "lake",
            "attrs",
            "uses",
            "threads",
            "rounds",
            "tsan-toolchain",
        ],
    )?;
    args.check(&[
        "lake",
        "attrs",
        "uses",
        "threads",
        "rounds",
        "no-solo",
        "tsan",
        "tsan-toolchain",
    ])?;
    let root = crate::util::repo_root();
    let tsan = args.has("tsan");
    let lake = if tsan {
        let bin = args.value("tsan-toolchain").map(PathBuf::from);
        build_tsan(&root, bin.or_else(tsan_bin).as_deref())?
    } else {
        args.value("lake")
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join("target/slean-toolchain/bin/lake"))
    };
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    let num = |key: &str, default: usize| -> Result<usize, String> {
        args.value(key).map_or(Ok(default), |v| {
            v.parse::<usize>()
                .ok()
                .filter(|n| *n > 0)
                .ok_or_else(|| format!("session-stress: --{key} {v}: a positive number"))
        })
    };
    let shape = Shape {
        attrs: num("attrs", 8)?,
        uses: num("uses", 16)?,
    };
    let threads = num("threads", 48)?;
    let rounds = num("rounds", if tsan { TSAN_ROUNDS } else { ROUNDS })?;
    let solo = !args.has("no-solo") && !tsan;
    run(&root, &lake, shape, threads, rounds, solo, tsan)
}

/// The parallel builds of the package under ThreadSanitizer (each about twelve times as long).
const TSAN_ROUNDS: usize = 2;

/// The nightly toolchain ThreadSanitizer builds use (`-Zsanitizer=thread`, `-Zbuild-std`, with
/// its `rust-src` component): rustc 1.103.0-nightly (47a8f579a 2026-12-20).
const TSAN_NIGHTLY: &str = "nightly-2026-12-21";

/// The ThreadSanitizer suppressions of [`build_tsan`]'s runs, from the repository's root.
const TSAN_SUPPRESSIONS: &str = "xtask/session-stress.tsan.supp";

/// The `bin` of the Rust that this machine names for them, if it isn't rustup's nightly.
fn tsan_bin() -> Option<PathBuf> {
    std::env::var_os("SLEAN_TSAN_TOOLCHAIN").map(PathBuf::from)
}

/// Where that Rust lies, or the nightly; none where there's neither.
pub(crate) fn tsan_rust() -> Option<PathBuf> {
    if let Some(bin) = tsan_bin() {
        return bin.parent().map(Path::to_path_buf);
    }
    let mut rustc = std::process::Command::new("rustc");
    rustc.args([&format!("+{TSAN_NIGHTLY}"), "--print", "sysroot"]);
    let said = rustc.output().ok().filter(|o| o.status.success())?;
    Some(String::from_utf8(said.stdout).ok()?.trim_end().into())
}

/// Whether the Rust at `rust` has its library's sources, which are built with ThreadSanitizer, too.
pub(crate) fn has_its_sources(rust: &Path) -> bool {
    rust.join("lib/rustlib/src/rust/library/Cargo.lock")
        .is_file()
}

/// spec 044 FR31: `slean` built with ThreadSanitizer, std included (`-Zbuild-std`: an
/// uninstrumented std's synchronization would read as races), into target/tsan, and a copy of
/// target/slean-toolchain whose `lean` it is (the library's `.olean` files are the same); the
/// copy's `lake`. `bin`: the nightly's directory, else `cargo +TSAN_NIGHTLY`.
fn build_tsan(root: &Path, bin: Option<&Path>) -> Result<PathBuf, String> {
    let toolchain = root.join("target/slean-toolchain");
    if !toolchain.join("bin/lean").exists() {
        return Err(format!(
            "session-stress --tsan: no toolchain at {} (`cargo xtask slean` first)",
            toolchain.display()
        ));
    }
    let target_dir = root.join("target/tsan");
    let host = crate::stdlib::target();
    let mut cmd = match bin {
        Some(b) => {
            let mut c = std::process::Command::new(b.join("cargo"));
            let path = std::env::join_paths(std::iter::once(b.to_path_buf()).chain(
                std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
            ))
            .map_err(|e| format!("session-stress --tsan: PATH: {e}"))?;
            c.env("PATH", path);
            c
        }
        None => {
            let mut c = std::process::Command::new("cargo");
            c.arg(format!("+{TSAN_NIGHTLY}"));
            c
        }
    };
    let status = cmd
        .args(["build", "-Zbuild-std", "--target", host, "--profile"])
        .args([
            "release-debug",
            "-p",
            "slean-cli",
            "--features",
            "slean-runtime",
        ])
        .args(["--bin", "slean"])
        .current_dir(root)
        .env("CARGO_TARGET_DIR", &target_dir)
        .env("RUSTC_BOOTSTRAP", "1")
        // the configuration's `-Zallow-features=` would refuse std's own features (build-std)
        .env("RUSTFLAGS", "-Zthreads=8 -Zsanitizer=thread")
        .env("CFLAGS", "-fsanitize=thread")
        .env("CXXFLAGS", "-fsanitize=thread")
        .status()
        .map_err(|e| format!("session-stress --tsan: cargo: {e}"))?;
    if !status.success() {
        return Err(format!(
            "session-stress --tsan: the ThreadSanitizer build failed ({status})"
        ));
    }
    let built = target_dir.join(host).join("release-debug/slean");
    let copy = target_dir.join("slean-toolchain");
    let _ = std::fs::remove_dir_all(&copy);
    crate::util::copy_tree(&toolchain, &copy)?;
    let lean = copy.join("bin/lean");
    std::fs::remove_file(&lean).map_err(|e| format!("{}: {e}", lean.display()))?;
    std::fs::copy(&built, &lean).map_err(|e| format!("{}: {e}", built.display()))?;
    Ok(copy.join("bin/lake"))
}

/// The reports ThreadSanitizer wrote under `dir` (its `log_path`), what [`TSAN_SUPPRESSIONS`] did not suppress: each by its
/// `SUMMARY` line and the file it is in, and its text.
fn tsan_reports(dir: &Path) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let Ok(entries) = std::fs::read_dir(dir) else {
        return out;
    };
    let mut files: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    files.sort();
    for f in files {
        let text = std::fs::read(&f).unwrap_or_default();
        let text = String::from_utf8_lossy(&text);
        for report in text.split("==================\n") {
            let summary = |l: &str| Some(l.strip_prefix("SUMMARY: ThreadSanitizer: ")?.to_string());
            let Some(summary) = report.lines().find_map(summary) else {
                continue;
            };
            let cut = match summary.starts_with("thread leak") && is_cut_off(report) {
                true if is_left_to_run(report) => continue,
                true => {
                    ", whose stack is cut off: ThreadSanitizer keeps its outer 255 frames, and what started the thread is an inner one"
                }
                false => "",
            };
            let said = format!("tsan: {summary}{cut} ({})", f.display());
            out.push((said, report.to_string()));
        }
    }
    out
}

/// Whether the stack of `report`, of a thread that nobody joined, lacks its innermost frames: it says where the thread was started, and
/// that's `pthread_create`. (So no suppression can name the function either: on Dec 25 a report on 1.18.0 was of this kind, and one on
/// 1.19.0, where a tactic deep in others had started a worker.)
fn is_cut_off(report: &str) -> bool {
    let frames = report.lines().map(str::trim_start);
    let mut innermost = frames.filter_map(|l| l.strip_prefix("#0 "));
    innermost
        .next()
        .is_some_and(|f| !f.starts_with("pthread_create "))
}

/// Whether the thread of `report` is of the kind that a build's end doesn't wait for (spec 044 FR53), by its name (spec 010 FR104):
/// for a report whose stack doesn't say who started it, which [`TSAN_SUPPRESSIONS`] goes by.
fn is_left_to_run(report: &str) -> bool {
    let mut lines = report.lines().map(str::trim_start);
    let named = lines.find_map(|l| l.strip_prefix("Thread T")?.split_once(" '"));
    named.is_some_and(|(_, rest)| {
        let name = rest.split('\'').next().unwrap_or_default();
        name == "lean-worker"
    })
}

/// [`USAGE`]'s check with `lake`, in `root`'s target directory.
fn run(
    root: &Path,
    lake: &Path,
    shape: Shape,
    threads: usize,
    rounds: usize,
    solo: bool,
    tsan: bool,
) -> Result<(), String> {
    let started = Instant::now();
    let scratch = root.join("target/session-stress");
    let _ = std::fs::remove_dir_all(&scratch);
    let tsan_logs = scratch.join("tsan");
    let extra: Vec<(String, String)> = if tsan {
        std::fs::create_dir_all(&tsan_logs).map_err(|e| format!("{}: {e}", tsan_logs.display()))?;
        vec![
            // cranelift's code is not instrumented
            ("SLEAN_JIT".into(), "0".into()),
            (
                "TSAN_OPTIONS".into(),
                format!(
                    "halt_on_error=0 report_signal_unsafe=0 history_size=4 log_path={} \
                     suppressions={}",
                    tsan_logs.join("report").display(),
                    root.join(TSAN_SUPPRESSIONS).display()
                ),
            ),
        ]
    } else {
        Vec::new()
    };
    let pkg = scratch.join("pkg");
    let modules = package(shape);
    write_package(&pkg, &modules, &lean_version(lake)?)?;
    let names: Vec<String> = modules.iter().map(|m| m.name.clone()).collect();
    let mut builds: Vec<(String, BTreeMap<String, Vec<u8>>)> = Vec::new();
    let mut failures: Vec<String> = Vec::new();
    if solo {
        let t = Instant::now();
        clean(&pkg);
        for (i, name) in names.iter().enumerate() {
            let cache = scratch.join("cache-solo");
            let log = scratch.join(format!("solo-{i}.log"));
            let out = lake_build(
                lake,
                &pkg,
                &cache,
                1,
                std::slice::from_ref(name),
                &log,
                &extra,
            )?;
            failures.extend(failed(&out, name, "solo"));
        }
        eprintln!(
            "session-stress: {} modules built one per process in {:.1} s",
            names.len(),
            t.elapsed().as_secs_f64()
        );
        builds.push(("solo".into(), outputs(&pkg, &names)?));
    }
    for round in 0..rounds {
        let t = Instant::now();
        clean(&pkg);
        let order = round_order(&names, round);
        let cache = scratch.join(format!("cache-{round}"));
        let log = scratch.join(format!("round-{round}.log"));
        let out = lake_build(lake, &pkg, &cache, threads, &order, &log, &extra)?;
        let label = format!("round {round}");
        failures.extend(failed(&out, "", &label));
        eprintln!(
            "session-stress: {label}: {} modules, LEAN_NUM_THREADS={threads}, {:.1} s",
            names.len(),
            t.elapsed().as_secs_f64()
        );
        builds.push((label, outputs(&pkg, &names)?));
    }
    let mismatches = compare(&builds);
    if tsan {
        let t = Instant::now();
        failures.extend(check_the_library(lake, &scratch, threads, &extra)?);
        eprintln!(
            "session-stress: leanchecker on the library's pack, LEAN_NUM_THREADS={threads}, {:.1} s",
            t.elapsed().as_secs_f64()
        );
        let reports = tsan_reports(&tsan_logs);
        // (in the check's output, which the full check keeps: the next run empties this directory)
        for (_, text) in reports.iter().take(5) {
            eprintln!("{text}");
        }
        failures.extend(reports.into_iter().map(|(said, _)| said));
    }
    let total = started.elapsed().as_secs_f64();
    if failures.is_empty() && mismatches.is_empty() {
        eprintln!(
            "session-stress: ok, {} modules x {} builds, every output byte-identical{}, {total:.1} s",
            names.len(),
            builds.len(),
            if tsan {
                ", no ThreadSanitizer report"
            } else {
                ""
            }
        );
        let _ = std::fs::remove_dir_all(&scratch);
        return Ok(());
    }
    let mut msg = format!(
        "session-stress: {} failed builds, {} differing outputs (spec 044 FR31; logs in {}):",
        failures.len(),
        mismatches.len(),
        scratch.display()
    );
    for line in failures.iter().chain(mismatches.iter()).take(40) {
        msg.push_str("\n  ");
        msg.push_str(line);
    }
    Err(msg)
}

/// The package's modules, in an order that builds each after its imports: the attribute modules,
/// the lemma modules, then the modules using them.
fn package(shape: Shape) -> Vec<Module> {
    let k_n = shape.attrs;
    let mut mods = Vec::new();
    for k in 0..k_n {
        mods.push(Module {
            name: format!("Stress.A{k}"),
            source: format!("import Lean\n\nregister_simp_attr s{k}_simp\n"),
        });
    }
    for k in 0..k_n {
        mods.push(Module {
            name: format!("Stress.L{k}"),
            source: format!(
                "import Stress.A{k}\n\n\
                 def f{k} (n : Nat) : Nat := n + {k} - {k}\n\n\
                 @[s{k}_simp] theorem f{k}_eq (n : Nat) : f{k} n = n := by unfold f{k}; omega\n"
            ),
        });
    }
    for k in 0..k_n {
        for j in 0..shape.uses {
            let attrs = use_attrs(k, j, k_n);
            let mut src = String::new();
            for a in &attrs {
                src.push_str(&format!("import Stress.L{a}\n"));
            }
            src.push('\n');
            for a in &attrs {
                src.push_str(&format!(
                    "theorem u{k}x{j}_s{a} (n : Nat) : f{a} (f{a} n) = n := by simp only [s{a}_simp]\n\n"
                ));
            }
            src.push_str(&format!(
                "theorem u{k}x{j}_omega (a b : Nat) (h : a < b) : a + {j} < b + {j} := by omega\n\n\
                 theorem u{k}x{j}_decide : ({j} : Nat) * 3 % 3 = 0 := by decide\n\n\
                 example (n : Nat) : f{k0} n = n := by\n  first\n  | omega\n  | simp only [s{k0}_simp]\n\n\
                 /-- error: injected {k} {j} -/\n#guard_msgs in\n\
                 #eval (throw (IO.userError \"injected {k} {j}\") : IO Unit)\n",
                k0 = attrs[0]
            ));
            mods.push(Module {
                name: format!("Stress.U{k}x{j}"),
                source: src,
            });
        }
    }
    mods
}

/// The attributes the `j`th module of attribute `k` imports, in its import order: `k` and up to
/// two others, so that the package's sessions import different sets of the attribute modules, in
/// different orders (their initializers then register the attributes' extensions at different
/// positions).
fn use_attrs(k: usize, j: usize, k_n: usize) -> Vec<usize> {
    let mut attrs = vec![k];
    if j % 2 == 1 {
        attrs.push((k + 1 + j) % k_n);
    }
    if j % 3 == 2 {
        attrs.push((k + 3 + 2 * j) % k_n);
    }
    attrs.dedup();
    let mut seen = Vec::new();
    attrs.retain(|a| {
        let fresh = !seen.contains(a);
        seen.push(*a);
        fresh
    });
    if j % 4 >= 2 {
        attrs.reverse();
    }
    attrs
}

/// The targets of the `round`th parallel build: every module, rotated and, every other round,
/// reversed, so that each round runs the sessions in another order.
fn round_order(names: &[String], round: usize) -> Vec<String> {
    let mut order = names.to_vec();
    if order.is_empty() {
        return order;
    }
    let shift = (round * 7919) % order.len();
    order.rotate_left(shift);
    if round % 2 == 1 {
        order.reverse();
    }
    order
}

/// Writes the package: a library `Stress` of `modules`, for the toolchain `version`.
fn write_package(pkg: &Path, modules: &[Module], version: &str) -> Result<(), String> {
    let write = |rel: &str, text: &str| -> Result<(), String> {
        let p = pkg.join(rel);
        if let Some(d) = p.parent() {
            std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
        }
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))
    };
    write(
        "lakefile.toml",
        "name = \"stress\"\ndefaultTargets = [\"Stress\"]\n\n[[lean_lib]]\nname = \"Stress\"\n",
    )?;
    write("lean-toolchain", &format!("leanprover/lean4:v{version}\n"))?;
    for m in modules {
        write(&format!("{}.lean", m.name.replace('.', "/")), &m.source)?;
    }
    Ok(())
}

/// The Lean version of the toolchain whose `lake` is `lake` (`lean --version`'s).
fn lean_version(lake: &Path) -> Result<String, String> {
    let lean = lake.with_file_name("lean");
    let o = std::process::Command::new(&lean)
        .arg("--version")
        .output()
        .map_err(|e| format!("session-stress: {} --version: {e}", lean.display()))?;
    let text = String::from_utf8_lossy(&o.stdout);
    text.split("version ")
        .nth(1)
        .and_then(|rest| rest.split([',', ' ']).next())
        .map(str::to_string)
        .ok_or_else(|| {
            format!(
                "session-stress: {} --version printed {text:?}",
                lean.display()
            )
        })
}

/// Removes the package's build directory.
fn clean(pkg: &Path) {
    let _ = std::fs::remove_dir_all(pkg.join(".lake"));
}

/// `lake build targets` in `pkg` with `threads` modules at once and the cache directory `cache`;
/// its output (the log's text). Err when `lake` could not run or timed out; a build that fails
/// returns its output for [`failed`] to read.
fn lake_build(
    lake: &Path,
    pkg: &Path,
    cache: &Path,
    threads: usize,
    targets: &[String],
    log: &Path,
    extra: &[(String, String)],
) -> Result<String, String> {
    let args = std::iter::once("build").chain(targets.iter().map(String::as_str));
    let args: Vec<&str> = args.collect();
    run_tool(lake, &args, pkg, cache, threads, log, extra).map(|(_, text)| text)
}

/// spec 014 FR16: `leanchecker --fresh` on a module of the library of the toolchain that `lake` is of, whose one pack
/// `threads` threads decode at once: what it said, if it didn't accept that. For ThreadSanitizer, which sees on every
/// processor what only some show: until 1.25.0 the threads handed each other the numbers of the expressions that they had
/// made with nothing that orders the expression before its number, so on ARM one could read one that wasn't there yet.
fn check_the_library(
    lake: &Path,
    scratch: &Path,
    threads: usize,
    extra: &[(String, String)],
) -> Result<Option<String>, String> {
    let checker = lake.with_file_name("leanchecker");
    let args = ["--fresh", "Init.Data.List.Lemmas"];
    let (cache, log) = (scratch.join("cache-check"), scratch.join("check.log"));
    let (code, text) = run_tool(&checker, &args, scratch, &cache, threads, &log, extra)?;
    Ok((code != 0).then(|| {
        format!(
            "leanchecker {}: exit {code}: {}",
            args.join(" "),
            last_lines(&text)
        )
    }))
}

/// `tool`, a program of a toolchain, with `args` in `dir`, `threads` threads and the cache directory `cache`, and
/// nothing of the caller's environment that would change what it runs: its exit code, and what it said (the text of
/// `log`). Err when it could not run, was ended or took too long.
fn run_tool(
    tool: &Path,
    args: &[&str],
    dir: &Path,
    cache: &Path,
    threads: usize,
    log: &Path,
    extra: &[(String, String)],
) -> Result<(i32, String), String> {
    let bin = tool
        .parent()
        .ok_or("session-stress: the toolchain's directory")?;
    let path = std::env::join_paths(std::iter::once(bin.to_path_buf()).chain(
        std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
    ))
    .map_err(|e| format!("session-stress: PATH: {e}"))?;
    let mut spec = Spec::new(tool, dir);
    spec.args = args.iter().map(Into::into).collect();
    spec.timeout = Duration::from_secs(1800);
    spec.env = vec![
        ("PATH".into(), Some(path)),
        ("LEAN_NUM_THREADS".into(), Some(threads.to_string().into())),
        ("XDG_CACHE_HOME".into(), Some(cache.into())),
        (
            "LAKE_CACHE_DIR".into(),
            Some(cache.join("lake-cache").into()),
        ),
        // No CDN: the package builds on the toolchain's own library.
        ("SLEAN_CDN".into(), Some("0".into())),
        ("LEAN_PATH".into(), None),
        ("ELAN_TOOLCHAIN".into(), None),
        ("SLEAN_TUNE".into(), None),
        ("SLEAN_OFF".into(), None),
        // A stock Lean's directory: one-module builds ran its `lean` and wrote `.olean` files
        // (the full check sets it for other checks), and the solo pass then tested stock Lean, not
        // this toolchain.
        ("LEAN_SYSROOT".into(), None),
        // `SLEAN_PACK=0`: `.olean` files in place of the packs the toolchain writes
        ("SLEAN_PACK".into(), None),
    ];
    spec.env
        .extend(extra.iter().map(|(k, v)| (k.into(), Some(v.into()))));
    let o = process::run(&spec, log)?;
    let text = std::fs::read_to_string(log).unwrap_or_default();
    match o.exit {
        Exit::Code(code) => Ok((code, text)),
        other => Err(format!(
            "session-stress: `{} {}` ({} arguments, LEAN_NUM_THREADS={threads}): {other}; log {}",
            tool.file_name().unwrap_or_default().display(),
            args.first().unwrap_or(&""),
            args.len(),
            log.display()
        )),
    }
}

/// The failures a build's output reports: each module whose build failed, with its first error,
/// labeled with the build; `expect` names the module a one-module build must report built.
fn failed(out: &str, expect: &str, label: &str) -> Vec<String> {
    let mut failures = Vec::new();
    // lake prints a module's errors after its `✖` line: they are read first
    let mut errors: BTreeMap<String, String> = BTreeMap::new();
    for line in out.lines() {
        if let Some(rest) = line.trim().strip_prefix("error: ")
            && let Some((file, msg)) = rest.split_once(".lean:")
        {
            errors
                .entry(file.replace('/', "."))
                .or_insert_with(|| msg.to_string());
        }
    }
    for line in out.lines() {
        let t = line.trim();
        if let Some(rest) = t.split("Building ").nth(1)
            && t.contains('✖')
        {
            let module = rest.split_whitespace().next().unwrap_or(rest).to_string();
            let why = errors.get(&module).cloned().unwrap_or_default();
            failures.push(format!("{label}: {module} failed {why}"));
        }
    }
    if failures.is_empty() && out.contains("build failed") {
        failures.push(format!("{label}: the build failed: {}", last_lines(out)));
    }
    if !expect.is_empty()
        && failures.is_empty()
        && !out
            .lines()
            .any(|l| l.contains("Built ") && l.contains(expect))
        && !out.contains("Build completed successfully")
    {
        failures.push(format!(
            "{label}: {expect} was not built: {}",
            last_lines(out)
        ));
    }
    failures
}

/// The last lines of a build's output, for a failure.
fn last_lines(out: &str) -> String {
    let lines: Vec<&str> = out.lines().collect();
    lines[lines.len().saturating_sub(5)..].join(" | ")
}

/// Each module's outputs after a build: the bytes of its parts (`.olean`, `.olean.server`,
/// `.olean.private`, `.ir.sig`, `.ir`) wherever the build put them: made from the rows of the pack
/// `lean` reads it from (`slean_pack::held::find`: its own `.slean`, or the package's
/// pack), else its part files. Empty when neither holds it. And its `.c`.
pub(crate) fn outputs(pkg: &Path, names: &[String]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let build = pkg.join(".lake/build");
    let lib = build.join("lib/lean");
    let mut files = BTreeMap::new();
    for name in names {
        let module: Name = slean_base::names::printed(name).collect();
        let parts = module_parts(&lib, &module)?;
        let all: Vec<u8> = parts
            .iter()
            .flat_map(|(part, bytes)| {
                let mut v = part.ext().as_bytes().to_vec();
                v.push(0);
                v.extend((bytes.len() as u64).to_le_bytes());
                v.extend_from_slice(bytes);
                v
            })
            .collect();
        files.insert(format!("{name}{PARTS}"), all);
        let rel = slean_base::modname::stem(&module);
        let c = build.join("ir").join(format!("{rel}.c"));
        if c.exists() {
            let bytes = std::fs::read(&c).map_err(|e| format!("{}: {e}", c.display()))?;
            files.insert(format!("ir/{rel}.c"), bytes);
        }
    }
    Ok(files)
}

/// The parts of `module` of the search-path directory `lib` (see [`outputs`]), in chain order.
fn module_parts(lib: &Path, module: &Name) -> Result<Vec<(Part, Vec<u8>)>, String> {
    if let Some(held) = slean_pack::held::find(lib, module) {
        return slean_pack::held::module_files(&held);
    }
    let mut parts = Vec::new();
    for part in Part::LEVELS {
        let p = slean_base::modname::path(lib, module, part);
        if p.exists() {
            let bytes = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            parts.push((part, bytes));
        }
    }
    Ok(parts)
}

/// The outputs that differ between the builds: each module's parts that a build lacks, and
/// each file whose bytes are not the first build's, or that one build wrote and another did not.
fn compare(builds: &[(String, BTreeMap<String, Vec<u8>>)]) -> Vec<String> {
    let mut diffs = Vec::new();
    let Some((first_label, first)) = builds.first() else {
        return diffs;
    };
    let keys: std::collections::BTreeSet<&String> =
        builds.iter().flat_map(|(_, files)| files.keys()).collect();
    for (label, files) in builds {
        for (key, bytes) in files {
            if bytes.is_empty() && key.ends_with(PARTS) {
                diffs.push(format!("{label}: {key} are missing"));
            }
        }
    }
    for (label, files) in &builds[1..] {
        for key in &keys {
            match (first.get(*key), files.get(*key)) {
                (Some(a), Some(b)) if a != b && !a.is_empty() && !b.is_empty() => {
                    diffs.push(format!("{label}: {key} differs from {first_label}'s"));
                }
                (Some(_), None) => diffs.push(format!("{label}: {key} was not written")),
                (None, Some(_)) => diffs.push(format!("{first_label}: {key} was not written")),
                _ => {}
            }
        }
    }
    diffs
}

/// The suffix of a module's parts' bytes in [`outputs`].
const PARTS: &str = ": its parts";

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::name;

    /// spec 044 FR31: the package's sessions import the attribute modules in different sets and
    /// orders (what makes their registries number the attributes' extensions differently), every
    /// module imports only modules built before it, and each round builds the targets in another
    /// order.
    #[test]
    fn the_stress_package_varies_its_sessions_imports_and_order() {
        let shape = Shape { attrs: 8, uses: 16 };
        let mods = package(shape);
        assert_eq!(mods.len(), 8 + 8 + 8 * 16);
        let mut sets = std::collections::BTreeSet::new();
        for (i, m) in mods.iter().enumerate() {
            let imports: Vec<&str> = m
                .source
                .lines()
                .filter_map(|l| l.strip_prefix("import Stress."))
                .collect();
            for imp in &imports {
                let at = mods
                    .iter()
                    .position(|n| n.name == format!("Stress.{imp}"))
                    .expect("an import of the package");
                assert!(at < i, "{} imports {imp}, built after it", m.name);
            }
            if m.name.contains(".U") {
                sets.insert(imports.join(","));
            }
        }
        // single imports, pairs, triples, and the same pair in both orders
        assert!(sets.len() > 40, "{} import lists", sets.len());
        assert!(sets.iter().any(|s| s.matches(',').count() == 2));
        assert!(
            sets.iter().any(|s| {
                let parts: Vec<&str> = s.split(',').collect();
                parts.len() == 2 && sets.contains(&format!("{},{}", parts[1], parts[0]))
            }),
            "no pair imported in both orders"
        );
        let names: Vec<String> = mods.iter().map(|m| m.name.clone()).collect();
        let orders: Vec<Vec<String>> = (0..3).map(|r| round_order(&names, r)).collect();
        assert_ne!(orders[0], orders[1]);
        assert_ne!(orders[1], orders[2]);
        for o in &orders {
            let mut sorted = o.clone();
            sorted.sort();
            let mut all = names.clone();
            all.sort();
            assert_eq!(sorted, all, "a round builds every module");
        }
    }

    /// spec 044 FR31: a module's parts are read from its part files when no pack holds it (a build
    /// that wrote `.olean` files), in chain order; none when nothing holds it.
    #[test]
    fn a_modules_parts_are_read_where_the_build_put_them() {
        let lib = std::env::temp_dir().join(format!("session-stress-parts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&lib);
        std::fs::create_dir_all(lib.join("Stress")).unwrap();
        let module = name!("Stress.A0").into();
        assert!(module_parts(&lib, &module).unwrap().is_empty());
        std::fs::write(lib.join("Stress/A0.ir"), b"ir").unwrap();
        std::fs::write(lib.join("Stress/A0.olean"), b"olean").unwrap();
        let parts = module_parts(&lib, &module).unwrap();
        assert_eq!(
            parts,
            vec![(Part::Olean, b"olean".to_vec()), (Part::Ir, b"ir".to_vec())]
        );
        let _ = std::fs::remove_dir_all(&lib);
    }

    /// spec 044 FR31: each ThreadSanitizer report its runs wrote is a failure, by its summary
    /// (positive control: no report, no failure).
    #[test]
    fn a_thread_sanitizer_report_fails_the_stress_check() {
        let dir = std::env::temp_dir().join(format!("session-stress-tsan-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        assert!(tsan_reports(&dir).is_empty());
        std::fs::write(
            dir.join("report.123"),
            "==================\nWARNING: ThreadSanitizer: data race (pid=123)\n  Write of size 8\n\
             SUMMARY: ThreadSanitizer: data race src/alloc.rs:995 in free_block_now\n",
        )
        .unwrap();
        let r = tsan_reports(&dir);
        assert_eq!(r.len(), 1, "{r:?}");
        assert!(
            r[0].0
                .starts_with("tsan: data race src/alloc.rs:995 in free_block_now ("),
            "{r:?}"
        );
        assert!(r[0].1.contains("  Write of size 8\n"), "{r:?}");
        // (two threads that nobody joined: of the second one the stack doesn't say what started it)
        let leak = |name: &str, innermost: &str| {
            format!(
                "==================\nWARNING: ThreadSanitizer: thread leak (pid=123)\n  Thread T4{name} (tid=5, finished) \
                 created by thread T3 at:\n    #0 {innermost}\n    #1 outer <null>\n\n\
                 SUMMARY: ThreadSanitizer: thread leak in x\n==================\n"
            )
        };
        let (whole, cut) = (
            "pthread_create <null> (lean+0x1)",
            "eval_tactic a.rs:1:2 (lean+0x2)",
        );
        std::fs::write(dir.join("report.123"), leak("", whole) + &leak("", cut)).unwrap();
        let r = tsan_reports(&dir);
        assert_eq!(r.len(), 2, "{r:?}");
        assert!(r[0].0.starts_with("tsan: thread leak in x ("), "{r:?}");
        let said = "tsan: thread leak in x, whose stack is cut off: ";
        assert!(r[1].0.starts_with(said), "{r:?}");
        // (of a worker it's no error. A whole stack goes by the suppressions, whatever the name, and one that's cut off stays an error where the
        // thread has another name, as a thread that a worker started.)
        for (name, innermost, reports) in [
            (" 'lean-worker'", cut, 0),
            (" 'lean-worker'", whole, 1),
            (" 'slean-helper'", cut, 1),
            (" 'lean-worker-2'", cut, 1),
        ] {
            std::fs::write(dir.join("report.123"), leak(name, innermost)).unwrap();
            let r = tsan_reports(&dir);
            assert_eq!(r.len(), reports, "{name}, {innermost}: {r:?}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR31, FR53: what's suppressed is no race, but leaks of the threads that a build's end doesn't wait for, by the
    /// whole name of the function that starts them. (A part of a name silences the leak of every thread that such a thread starts, too:
    /// the names of its closures have the function in them.) And each function is there by that name, and starts a thread itself. (Dec 27: the
    /// one that starts the workers had been given another name, and the check, which a release alone asks, called each worker of a build that
    /// was done a leak.)
    #[test]
    fn suppressions_name_one_thread() {
        let text = include_str!("../session-stress.tsan.supp");
        let threads: Vec<&str> = text.lines().filter(|l| !l.starts_with('#')).collect();
        assert_eq!(threads.len(), 2, "{threads:?}");
        for pair in threads.chunks(2) {
            let whole = |l: &str| Some(l.strip_prefix("thread:^")?.strip_suffix('$')?.to_string());
            let name = whole(pair[0]).unwrap();
            assert!(!name.contains('*'), "{name}");
            let path = name.split("::<").next().unwrap();
            let (_, inside) = path.split_once("slean_rt_core::").expect("of the runtime");
            let (module, function) = (inside.split("::").next(), path.rsplit("::").next());
            let file = format!("engines/slean-rt-core/src/{}.rs", module.unwrap());
            let source = std::fs::read_to_string(crate::util::repo_root().join(file)).unwrap();
            let called = [
                format!("fn {}(", function.unwrap()),
                format!("fn {}<", function.unwrap()),
            ];
            let (_, body) = called
                .iter()
                .find_map(|f| source.split_once(f))
                .unwrap_or_else(|| panic!("no function {name}"));
            let body = body
                .split("\n}\n")
                .next()
                .unwrap()
                .split("\n    }\n")
                .next()
                .unwrap();
            assert!(body.contains("spawn"), "{name} starts no thread: {body}");
            assert_eq!(whole(pair[1]).unwrap(), format!("{name} (.llvm.*)"));
        }
    }

    /// spec 044 FR31: a failed module is reported with its first error, and an output that differs
    /// between builds or is missing fails the check (positive controls).
    #[test]
    fn failures_and_differing_outputs_fail_the_stress_check() {
        let out = "✔ [5/13] Built Stress.L1 (1s)\n\
                   ✖ [6/13] Building Stress.U3x2 (1s)\n\
                   error: Stress/U3x2.lean:3:38: `simp` made no progress\n\
                   error: build failed\n";
        let f = failed(out, "", "round 1");
        assert_eq!(
            f,
            vec!["round 1: Stress.U3x2 failed 3:38: `simp` made no progress"],
            "the module, with its first error printed after its line"
        );
        let ok = "✔ [2/2] Built Stress.A0 (1s)\nBuild completed successfully (2 jobs).\n";
        assert!(failed(ok, "Stress.A0", "solo").is_empty());
        let parts = format!("Stress.A0{PARTS}");
        let a: BTreeMap<String, Vec<u8>> = [
            (parts.clone(), vec![7u8]),
            ("ir/Stress/A0.c".to_string(), vec![1u8]),
        ]
        .into_iter()
        .collect();
        let mut b = a.clone();
        assert!(compare(&[("solo".into(), a.clone()), ("round 0".into(), b.clone())]).is_empty());
        b.insert("ir/Stress/A0.c".into(), vec![2u8]);
        let d = compare(&[("solo".into(), a.clone()), ("round 0".into(), b)]);
        assert_eq!(d, vec!["round 0: ir/Stress/A0.c differs from solo's"]);
        // a file one build wrote and another did not, and parts no pack holds
        let mut unwritten = a.clone();
        unwritten.remove("ir/Stress/A0.c");
        unwritten.insert(parts.clone(), Vec::new());
        let d = compare(&[("solo".into(), a.clone()), ("round 0".into(), unwritten)]);
        assert_eq!(d.len(), 2, "{d:?}");
        // a file no build wrote (a toolchain that writes no `.c` for the module) is no difference
        let mut no_c = a.clone();
        no_c.remove("ir/Stress/A0.c");
        assert!(compare(&[("solo".into(), no_c.clone()), ("round 0".into(), no_c)]).is_empty());
    }
}
