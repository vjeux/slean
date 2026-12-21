//! spec 044 FR31: `cargo xtask session-stress`: a parallel `lake build`, whose modules run as
//! in-process sessions many at a time, builds what each module built alone builds. The package's
//! modules register simp attributes in their initializers and import them in different sets and
//! orders, so that its sessions number their registries differently; their proofs use those
//! attributes, core tactics and injected exceptions. The package is built module by module, a
//! `lake` process each (one session per process), then [`ROUNDS`] times in one `lake build` each
//! with `LEAN_NUM_THREADS` modules at once and the targets in another order each round: every
//! module must build every time, and its outputs must be the same bytes in every build (its parts'
//! hashes as its pack records them, and its `.c`). A session reading another session's state fails it: the version branches'
//! sessions that lost spec 044 FR3's registry guards (v4.34.1-slean.1.7.0) left a later session's
//! own simp set empty, and a module that passed alone failed ("`simp` made no progress").

use slean_oracle::process::{self, Exit, Spec};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  session-stress [--lake LAKE] [--attrs K] [--uses J] [--threads T] [--rounds R] [--no-solo]
      spec 044 FR31: generates a package of K modules that each register a simp attribute, K that
      tag lemmas with them and K x J that import 1 to 3 of those in different sets and orders and
      prove with them, core tactics and injected exceptions (default K 8, J 16: 144 modules). It
      builds the package module by module, a `lake` process each (unless --no-solo), then R times
      (default 3) in one `lake build` each with LEAN_NUM_THREADS=T (default 48) and the targets in
      another order each round, from a clean build and cache directory each time. Fails unless
      every module builds every time and its outputs (its parts' hashes as its pack records them,
      its .c) are identical across all builds. LAKE defaults to target/slean-toolchain/bin/lake (`cargo xtask slean`).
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
    let args = crate::util::Args::parse(args, &["lake", "attrs", "uses", "threads", "rounds"])?;
    args.check(&["lake", "attrs", "uses", "threads", "rounds", "no-solo"])?;
    let root = crate::util::repo_root();
    let lake = args
        .value("lake")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-toolchain/bin/lake"));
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
    let rounds = num("rounds", ROUNDS)?;
    run(&root, &lake, shape, threads, rounds, !args.has("no-solo"))
}

/// [`USAGE`]'s check with `lake`, in `root`'s target directory.
fn run(
    root: &Path,
    lake: &Path,
    shape: Shape,
    threads: usize,
    rounds: usize,
    solo: bool,
) -> Result<(), String> {
    let started = Instant::now();
    let scratch = root.join("target/session-stress");
    let _ = std::fs::remove_dir_all(&scratch);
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
            let out = lake_build(lake, &pkg, &cache, 1, std::slice::from_ref(name), &log)?;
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
        let out = lake_build(lake, &pkg, &cache, threads, &order, &log)?;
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
    let total = started.elapsed().as_secs_f64();
    if failures.is_empty() && mismatches.is_empty() {
        eprintln!(
            "session-stress: ok, {} modules x {} builds, every output byte-identical, {total:.1} s",
            names.len(),
            builds.len()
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
) -> Result<String, String> {
    let bin = lake
        .parent()
        .ok_or("session-stress: the lake's directory")?;
    let path = std::env::join_paths(std::iter::once(bin.to_path_buf()).chain(
        std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
    ))
    .map_err(|e| format!("session-stress: PATH: {e}"))?;
    let mut spec = Spec::new(lake, pkg);
    spec.args = std::iter::once("build".into())
        .chain(targets.iter().map(Into::into))
        .collect();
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
    ];
    let o = process::run(&spec, log)?;
    let text = std::fs::read_to_string(log).unwrap_or_default();
    match o.exit {
        Exit::Code(_) => Ok(text),
        other => Err(format!(
            "session-stress: `lake build` ({} targets, LEAN_NUM_THREADS={threads}): {other}; log {}",
            targets.len(),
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

/// Each module's outputs after a build: the hashes of its parts (`.olean`, `.olean.server`,
/// `.olean.private`, `.ir.sig`, `.ir`) as the pack holding it records them (Lake's hashes of the
/// parts' bytes: the package's `.package.slean`, or the module's own `.slean`), empty when no pack
/// holds it, and its `.olean`, `.ilean` and `.c` files where the build wrote them.
fn outputs(pkg: &Path, names: &[String]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    use slean_pack::held::Held;
    let build = pkg.join(".lake/build");
    let lib = build.join("lib/lean");
    let package = std::fs::read_dir(&lib).ok().and_then(|d| {
        d.flatten()
            .map(|e| e.path())
            .find(|p| p.to_string_lossy().ends_with(".package.slean"))
    });
    let mut files = BTreeMap::new();
    for name in names {
        let rel = name.replace('.', "/");
        let own = lib.join(format!("{rel}.slean"));
        let held = if own.exists() {
            Some(Held::Own(own))
        } else {
            package.clone().map(Held::Package)
        };
        let parts = held
            .as_ref()
            .and_then(|h| slean_pack::local_pack::part_hashes_of_held(h, name))
            .map(|ps| format!("{ps:?}").into_bytes())
            .unwrap_or_default();
        files.insert(format!("{name}{PARTS}"), parts);
        for ext in ["olean", "ilean"] {
            let p = lib.join(format!("{rel}.{ext}"));
            if p.exists() {
                let bytes = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
                files.insert(format!("lib/lean/{rel}.{ext}"), bytes);
            }
        }
        let c = build.join("ir").join(format!("{rel}.c"));
        if c.exists() {
            let bytes = std::fs::read(&c).map_err(|e| format!("{}: {e}", c.display()))?;
            files.insert(format!("ir/{rel}.c"), bytes);
        }
    }
    Ok(files)
}

/// The outputs that differ between the builds: each module's parts' hashes that a build lacks, and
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

/// The suffix of a module's parts' hashes in [`outputs`].
const PARTS: &str = ": its parts' hashes";

#[cfg(test)]
mod tests {
    use super::*;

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
