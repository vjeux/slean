//! `cargo task corpus bisect` (spec 041 FR8): which Rust ports make slean write a module of a
//! corpus package differently. Each differing module is compiled again with the command line its
//! reference trace records (Lake's own), in a copy of the reference's build tree at the path the
//! builds ran in: by the reference (the positive control: its outputs must be those of the tree),
//! by slean with every port, with none (`SLEAN_RUST=none`: still differing is not a port's), and
//! then with groups of ports (the oracle's search, spec 040 FR21) down to single modules.

use super::prepare::{cow_copy, remove};
use super::report::Report;
use crate::rust_bisect::{self, Config};
use slean_oracle::process::{self, Exit, Spec};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The outputs a module compilation writes, by the flag naming them.
const OUTPUT_FLAGS: &[(&str, &[&str])] = &[
    ("-o", &["", ".server", ".private"]),
    ("-i", &[""]),
    ("-c", &[""]),
];

/// A module's compilation as its trace records it.
#[derive(Clone, Debug)]
pub struct Compile {
    pub module: String,
    pub lean_path: String,
    /// The arguments after `lean`.
    pub args: Vec<String>,
    /// The toolchain directory the build ran `lean` from (its `bin/lean`'s grandparent): the
    /// runner's per-run copy, which compilations may read (plugins such as Lake's shared
    /// library) and which is gone after the build.
    pub toolchain: PathBuf,
}

/// The command a module's `.trace` records (`.> LEAN_PATH=… <lean> <args…>`).
pub fn compile_of_trace(module: &str, trace_text: &str) -> Result<Compile, String> {
    let v: serde_json::Value =
        serde_json::from_str(trace_text).map_err(|e| format!("{module}.trace: {e}"))?;
    let msg = v["log"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|m| m["message"].as_str())
        .find_map(|m| m.strip_prefix(".> "))
        .ok_or_else(|| {
            format!("{module}: its trace records no command (restored from a cache?)")
        })?;
    let mut words = msg.split(' ');
    let lean_path = words
        .next()
        .and_then(|w| w.strip_prefix("LEAN_PATH="))
        .ok_or_else(|| format!("{module}: no LEAN_PATH in its trace's command"))?
        .to_string();
    let lean = words.next().unwrap_or("");
    if !lean.ends_with("/lean") {
        return Err(format!(
            "{module}: its trace's command runs {lean}, not lean"
        ));
    }
    Ok(Compile {
        module: module.to_string(),
        lean_path,
        toolchain: Path::new(lean)
            .parent()
            .and_then(Path::parent)
            .map(Path::to_path_buf)
            .unwrap_or_default(),
        args: words.map(str::to_string).collect(),
    })
}

/// The arguments with every output redirected into `dir`, and the outputs (name → path).
pub fn redirect(args: &[String], dir: &Path) -> (Vec<String>, Vec<(String, PathBuf)>) {
    let mut out = args.to_vec();
    let mut files = vec![];
    for i in 0..out.len().saturating_sub(1) {
        if let Some((flag, parts)) = OUTPUT_FLAGS.iter().find(|(f, _)| *f == out[i]) {
            let base = dir.join(format!("out{flag}"));
            out[i + 1] = base.to_string_lossy().to_string();
            for p in *parts {
                files.push((
                    format!("{flag}{p}"),
                    PathBuf::from(format!("{}{p}", base.display())),
                ));
            }
        }
    }
    (out, files)
}

/// The original output paths of a compilation (name → path in the tree it ran in).
fn original_outputs(args: &[String]) -> Vec<(String, PathBuf)> {
    let mut files = vec![];
    for i in 0..args.len().saturating_sub(1) {
        if let Some((flag, parts)) = OUTPUT_FLAGS.iter().find(|(f, _)| *f == args[i]) {
            for p in *parts {
                files.push((
                    format!("{flag}{p}"),
                    PathBuf::from(format!("{}{p}", args[i + 1])),
                ));
            }
        }
    }
    files
}

/// Content hashes of the files that exist.
fn hashes(files: &[(String, PathBuf)]) -> BTreeMap<String, String> {
    files
        .iter()
        .filter(|(_, p)| p.is_file())
        .filter_map(|(n, p)| Some((n.clone(), slean_oracle::hash::file(p).ok()?.hex())))
        .collect()
}

/// The modules whose outputs differ in a package's comparison: from `.lake/build/lib/lean/`
/// paths of `.olean` parts and `.ilean` files, and `.lake/build/ir/` paths of `.c` files, in the
/// order listed.
pub fn differing_modules(differ: &[String]) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = vec![];
    for f in differ {
        let found = [
            (
                ".lake/build/lib/lean/",
                &[".olean.private", ".olean.server", ".olean", ".ilean"][..],
            ),
            (".lake/build/ir/", &[".c"][..]),
        ]
        .iter()
        .find_map(|(dir, exts)| {
            let i = f.find(dir)?;
            let rel = &f[i + dir.len()..];
            let stem = exts.iter().find_map(|s| rel.strip_suffix(s))?;
            Some((i, stem))
        });
        let Some((i, stem)) = found else {
            continue;
        };
        let m = (
            f[..i + ".lake/build".len()].to_string(),
            stem.replace('/', "."),
        );
        if !out.contains(&m) {
            out.push(m);
        }
    }
    out
}

/// FR8: whether `lean`'s toolchain is linked all-Rust (its build stamp's `link`), where
/// `SLEAN_RUST` switches nothing (there are no originals to fall back to), so that ports cannot be
/// bisected.
pub fn all_rust(lean: &Path) -> bool {
    lean.parent()
        .and_then(Path::parent)
        .and_then(|d| std::fs::read_to_string(d.join("slean-build.json")).ok())
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
        .is_some_and(|v| v["link"] == "all-rust")
}

pub struct Bisect<'a> {
    pub reference_lean: PathBuf,
    pub slean_lean: PathBuf,
    pub cwd: &'a Path,
    pub scratch: &'a Path,
    pub jobs: usize,
    /// How the last failed compilation ended (exit and output tail).
    pub last_failure: std::sync::Mutex<Option<String>>,
    /// Where the SLEAN_RUST_CHECK logs are kept (`<module>-<culprit>.jsonl`), if anywhere.
    pub keep_check_logs: Option<PathBuf>,
    /// How long one compilation may run.
    pub compile_timeout: Duration,
}

impl Bisect<'_> {
    /// Compiles `c` with `lean` (and `rust` as `SLEAN_RUST` when set) into a scratch directory
    /// and returns its outputs' hashes.
    fn run(
        &self,
        c: &Compile,
        lean: &Path,
        rust: Option<&str>,
        tag: &str,
    ) -> Result<BTreeMap<String, String>, String> {
        let own: Vec<(String, String)> = rust
            .map(|r| ("SLEAN_RUST".to_string(), r.to_string()))
            .into_iter()
            .collect();
        self.run_env(c, lean, own, tag)
    }

    /// [`Bisect::run`] with these variables set for slean.
    fn run_env(
        &self,
        c: &Compile,
        lean: &Path,
        own: Vec<(String, String)>,
        tag: &str,
    ) -> Result<BTreeMap<String, String>, String> {
        let dir = self.scratch.join(format!("{}-{tag}", c.module));
        remove(&dir)?;
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let (args, files) = redirect(&c.args, &dir);
        let spec: Spec = super::prepare::build_spec(
            lean,
            &args,
            self.cwd,
            lean.parent().unwrap(),
            4,
            &dir.join("cache-home"),
            &[("LEAN_PATH".to_string(), c.lean_path.clone())],
            &own,
            None,
            self.compile_timeout,
        );
        let log = dir.join("log.txt");
        let o = process::run(&spec, &log)?;
        // A compilation that times out or fails differs from the reference's (its outputs are
        // missing): a configuration that hangs is not one that restores the reference's outputs.
        if o.exit != Exit::Code(0) {
            // Kept for `failure`: the end of what the compiler printed.
            let text = std::fs::read_to_string(&log).unwrap_or_default();
            let tail: Vec<&str> = text.lines().rev().take(3).collect();
            let tail: Vec<&str> = tail.into_iter().rev().collect();
            *self.last_failure.lock().unwrap() = Some(format!("{} ({})", o.exit, tail.join(" ⏎ ")));
        }
        let h = hashes(&files);
        remove(&dir)?;
        Ok(h)
    }

    /// How the last compilation that failed ended, if one did (taken).
    fn failure(&self) -> Option<String> {
        self.last_failure.lock().unwrap().take()
    }
}

/// Moves a traced compilation off the runner's per-run toolchain directory (named after the
/// run's process, which may still be building with it) to this bisection's own: the paths in its
/// arguments, its `LEAN_PATH` and its setup file (in the work copy) are rewritten.
fn privatize(c: &mut Compile) -> Result<(), String> {
    let old = c.toolchain.to_string_lossy().to_string();
    let Some(root) = c.toolchain.parent() else {
        return Ok(());
    };
    if old.is_empty() || root.file_name().is_none_or(|n| n != "toolchain") {
        return Ok(());
    }
    let new_dir = root.join(format!("bisect-{}", std::process::id()));
    let new = new_dir.to_string_lossy().to_string();
    for a in c.args.iter_mut() {
        *a = a.replace(&old, &new);
    }
    c.lean_path = c.lean_path.replace(&old, &new);
    if let Some(i) = c.args.iter().position(|a| a == "--setup")
        && let Some(setup) = c.args.get(i + 1)
        && let Ok(text) = std::fs::read_to_string(setup)
        && text.contains(&old)
    {
        std::fs::write(setup, text.replace(&old, &new)).map_err(|e| format!("{setup}: {e}"))?;
    }
    c.toolchain = new_dir;
    Ok(())
}

/// The runner's per-run toolchain directories that traced compilations read from (Lake's shared
/// library as a plugin, say), recreated for the side that compiles and removed afterwards.
#[derive(Default)]
struct Slots {
    /// Each slot this bisection made, with the toolchain directory it holds now.
    made: Vec<(PathBuf, PathBuf)>,
}

impl Slots {
    /// Makes `slot` a copy of the toolchain of `lean` (its `bin/lean`'s grandparent), unless
    /// the slot existed before the bisection (a toolchain installed there).
    fn use_side(&mut self, slot: &Path, lean: &Path) -> Result<(), String> {
        let tc = lean
            .parent()
            .and_then(Path::parent)
            .ok_or("a lean without a toolchain directory")?
            .to_path_buf();
        if let Some(e) = self.made.iter_mut().find(|(s, _)| s == slot) {
            if e.1 != tc {
                remove(slot)?;
                cow_copy(&tc, slot)?;
                e.1 = tc;
            }
            return Ok(());
        }
        if slot.as_os_str().is_empty() || slot.exists() {
            return Ok(());
        }
        if let Some(p) = slot.parent() {
            std::fs::create_dir_all(p).map_err(|e| e.to_string())?;
        }
        cow_copy(&tc, slot)?;
        self.made.push((slot.to_path_buf(), tc));
        Ok(())
    }

    /// Every slot made holds `lean`'s toolchain.
    fn use_side_all(&mut self, lean: &Path) -> Result<(), String> {
        let slots: Vec<PathBuf> = self.made.iter().map(|(s, _)| s.clone()).collect();
        for s in slots {
            self.use_side(&s, lean)?;
        }
        Ok(())
    }

    fn clear(&mut self) {
        for (s, _) in self.made.drain(..) {
            let _ = remove(&s);
        }
    }
}

/// Bisects the ports for the differing `modules` of the reference tree `tree`, whose builds ran
/// at `work` (the tree is copied there for the duration). Returns the report's lines.
pub fn bisect(
    tree: &Path,
    work: &Path,
    modules: &[(String, String)],
    b: &Bisect,
    fanout: usize,
) -> Result<Vec<String>, String> {
    if work.exists() {
        return Err(format!(
            "{} exists: a corpus build may be running there; wait for it or remove it",
            work.display()
        ));
    }
    cow_copy(tree, work)?;
    let mut slots = Slots::default();
    let result = (|| {
        let mut lines = vec![];
        let mut items: Vec<Compile> = vec![];
        let mut expected: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
        for (build, m) in modules {
            let trace = work
                .join(build)
                .join("lib/lean")
                .join(format!("{}.trace", m.replace('.', "/")));
            let text =
                std::fs::read_to_string(&trace).map_err(|e| format!("{}: {e}", trace.display()))?;
            let mut c = compile_of_trace(m, &text)?;
            privatize(&mut c)?;
            let want = hashes(&original_outputs(&c.args));
            let _ = b.failure();
            slots.use_side(&c.toolchain, &b.reference_lean)?;
            let again = b.run(&c, &b.reference_lean, None, "reference")?;
            if again != want {
                lines.push(match b.failure() {
                    Some(f) => format!("{m}: the reference's own recompile fails, {f}: skipped"),
                    None => format!("{m}: the reference compiles it differently from its own build (not deterministic): skipped"),
                });
                continue;
            }
            slots.use_side(&c.toolchain, &b.slean_lean)?;
            let all = b.run(&c, &b.slean_lean, None, "slean")?;
            if all == want {
                lines.push(format!("{m}: slean compiles it alone as the reference does (the difference comes from its imports): skipped"));
                continue;
            }
            // spec 001 FR9: slean's bytes may be one of the reference's own outputs (a race in
            // Lean: two tasks realizing one constant). The reference compiles it again single-
            // threaded and twice more as built.
            slots.use_side(&c.toolchain, &b.reference_lean)?;
            let mut single = c.clone();
            single.args.insert(0, "-j1".to_string());
            let mut reproduced = None;
            for (i, cc) in [&single, &c, &c].into_iter().enumerate() {
                if b.run(cc, &b.reference_lean, None, "reference-again")? == all {
                    reproduced = Some(if i == 0 { "with -j1" } else { "on a rerun" });
                    break;
                }
            }
            slots.use_side(&c.toolchain, &b.slean_lean)?;
            if let Some(how) = reproduced {
                lines.push(format!("{m}: the reference itself produces slean's outputs {how} (nondeterministic in Lean; within its range, spec 001 FR9): skipped"));
                continue;
            }
            // spec 001 DEC-4: heartbeat counts are not reproduced, so a search that runs out of
            // heartbeats in Lean may succeed in slean. Only when the reference with raised limits
            // produces slean's exact outputs is the module heartbeat-dependent.
            slots.use_side(&c.toolchain, &b.reference_lean)?;
            let mut raised = c.clone();
            raised.args.insert(0, "-DmaxHeartbeats=2000000".to_string());
            raised
                .args
                .insert(0, "-DsynthInstance.maxHeartbeats=400000".to_string());
            let with_raised = b.run(&raised, &b.reference_lean, None, "reference-raised")?;
            slots.use_side(&c.toolchain, &b.slean_lean)?;
            if with_raised == all {
                lines.push(format!("{m}: heartbeat-dependent (spec 001 DEC-4): the reference with raised heartbeat limits (maxHeartbeats 2000000, synthInstance.maxHeartbeats 400000) produces slean's outputs: skipped"));
                continue;
            }
            if all_rust(&b.slean_lean) {
                lines.push(format!(
                    "{m}: differs, and is neither within the reference's range (spec 001 FR9) nor heartbeat-dependent; {} is linked all-Rust (no originals: SLEAN_RUST switches nothing), so its ports cannot be bisected: bisect commits instead",
                    b.slean_lean.display()
                ));
                continue;
            }
            let none = b.run(&c, &b.slean_lean, Some("none"), "none")?;
            if none != want {
                lines.push(format!(
                    "{m}: slean with every port off (SLEAN_RUST=none) still differs: not a port's"
                ));
                continue;
            }
            expected.insert(m.clone(), want);
            items.push(c);
        }
        if items.is_empty() {
            return Ok(lines);
        }
        slots.use_side_all(&b.slean_lean)?;
        let ported = ported_modules(&b.slean_lean)?;
        let names: Vec<String> = items.iter().map(|c| c.module.clone()).collect();
        let by_name: BTreeMap<String, Compile> = items
            .iter()
            .map(|c| (c.module.clone(), c.clone()))
            .collect();
        let mut counter = 0usize;
        let mut run = |configs: &[Config]| -> Result<Vec<BTreeSet<String>>, String> {
            let mut work_items = vec![];
            for (ci, cfg) in configs.iter().enumerate() {
                for it in &cfg.items {
                    work_items.push((ci, it.clone(), cfg.on.join(",")));
                }
            }
            counter += 1;
            let round = counter;
            let results = crate::util::par_map(&work_items, b.jobs, |(ci, it, on)| {
                let c = &by_name[it];
                b.run(c, &b.slean_lean, Some(on), &format!("r{round}-c{ci}"))
                    .map(|h| (*ci, it.clone(), h != expected[it]))
            });
            let mut failing = vec![BTreeSet::new(); configs.len()];
            for r in results {
                let (ci, it, differs) = r?;
                if differs {
                    failing[ci].insert(it);
                }
            }
            Ok(failing)
        };
        let culprits = rust_bisect::search(&ported, &names, fanout, &mut run)?;
        if culprits.is_empty() {
            lines.push(format!(
                "{}: no single port breaks them alone (ports together do)",
                names.join(", ")
            ));
        }
        let confirmed = rust_bisect::confirm(&ported, &culprits, &mut run)?;
        let culprit_names: Vec<String> = confirmed.iter().map(|c| c.module.clone()).collect();
        for c in confirmed {
            let breaks: Vec<String> = culprits
                .iter()
                .find(|x| x.module == c.module)
                .map(|x| x.breaks.clone())
                .unwrap_or_default();
            lines.push(format!(
                "{} breaks {} alone; with every other port on: {}",
                c.module,
                breaks.join(", "),
                if c.unconfirmed.is_empty() {
                    "confirmed".to_string()
                } else {
                    format!("NOT confirmed for {}", c.unconfirmed.join(", "))
                }
            ));
            // The functions: the culprit's entry points checked against Lean's (SLEAN_RUST_CHECK)
            // with the other culprits off, so that Lean calls into this one.
            if let Some(m) = breaks.first() {
                lines.push(check_line(
                    b,
                    &by_name[m],
                    &expected[m],
                    &c.module,
                    &culprit_names,
                )?);
            }
        }
        Ok(lines)
    })();
    let _ = remove(work);
    slots.clear();
    result
}

/// `SLEAN_RUST_CHECK` on one culprit for a module it breaks (the other culprits off, so that Lean
/// calls into it): the entry points whose results differ from Lean's, and whether keeping Lean's
/// results gives the reference's outputs.
fn check_line(
    b: &Bisect,
    c: &Compile,
    want: &BTreeMap<String, String>,
    culprit: &str,
    culprits: &[String],
) -> Result<String, String> {
    // spec 004 FR27: a toolchain built without check mode ignores SLEAN_RUST_CHECK, which would
    // read as "no entry point differs".
    if let Some(tc) = b.slean_lean.parent().and_then(|p| p.parent())
        && let Err(e) = crate::util::require_crosscheck(tc, "the check line")
    {
        return Ok(format!(
            "  {culprit}: SLEAN_RUST_CHECK on {}: not run ({e})",
            c.module
        ));
    }
    let log = b.scratch.join(format!("{}-check.log", c.module));
    let _ = std::fs::remove_file(&log);
    let mut own = vec![
        ("SLEAN_RUST_CHECK".to_string(), culprit.to_string()),
        (
            "SLEAN_RUST_CHECK_LOG".to_string(),
            log.to_string_lossy().to_string(),
        ),
    ];
    // Kept logs say where each differing state or result differs.
    if b.keep_check_logs.is_some() {
        own.push(("SLEAN_RUST_CHECK_VERBOSE".to_string(), "1".to_string()));
    }
    let others: Vec<String> = culprits
        .iter()
        .filter(|x| x.as_str() != culprit)
        .map(|x| format!("-{x}"))
        .collect();
    if !others.is_empty() {
        own.push((
            "SLEAN_RUST".to_string(),
            format!("all,{}", others.join(",")),
        ));
    }
    let got = b.run_env(c, &b.slean_lean, own, "check")?;
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    if let Some(d) = &b.keep_check_logs {
        let _ = std::fs::create_dir_all(d);
        let _ = std::fs::write(d.join(format!("{}-{culprit}.jsonl", c.module)), &text);
    }
    let mut found: Vec<String> = vec![];
    for l in text.lines() {
        let j: serde_json::Value = serde_json::from_str(l).unwrap_or_default();
        let (Some(f), Some(call)) = (j["function"].as_str(), j["call"].as_u64()) else {
            continue;
        };
        let s = format!("{f} (call {call})");
        if !found.contains(&s) {
            found.push(s);
        }
    }
    let kept = if got == *want {
        "identical to the reference's"
    } else {
        "still different"
    };
    Ok(if found.is_empty() {
        format!(
            "  {culprit}: SLEAN_RUST_CHECK on {}: no entry point differs from Lean's (the difference is in code the port's Rust calls directly); outputs {kept}",
            c.module
        )
    } else {
        format!(
            "  {culprit}: SLEAN_RUST_CHECK on {}: {} differ from Lean's; with Lean's results kept, outputs {kept}",
            c.module,
            found.join(", ")
        )
    })
}

/// The ported modules slean reports (`--slean-ported`), Lake's left out (a compilation never
/// runs them).
pub fn ported_modules(slean_lean: &Path) -> Result<Vec<String>, String> {
    ported_modules_with(slean_lean, false)
}

/// [`ported_modules`], with Lake's when `lake` (a `lake` command runs them).
pub fn ported_modules_with(slean_lean: &Path, lake: bool) -> Result<Vec<String>, String> {
    let o = std::process::Command::new(slean_lean)
        .arg("--slean-ported")
        .output()
        .map_err(|e| format!("{}: {e}", slean_lean.display()))?;
    let text = String::from_utf8_lossy(&o.stdout);
    let mut v = vec![];
    for l in text.lines() {
        let j: serde_json::Value = serde_json::from_str(l).unwrap_or_default();
        if j["ported"].as_bool() == Some(true)
            && let Some(m) = j["module"].as_str()
            && (lake || !m.starts_with("Lake."))
        {
            v.push(m.to_string());
        }
    }
    if v.is_empty() {
        return Err(format!("{} lists no ported module", slean_lean.display()));
    }
    Ok(v)
}

/// The reference tree, its workspace subdirectory, the build path and the differing modules of
/// `package` in a corpus report.
pub fn from_report(
    report: &Report,
    package: &str,
) -> Result<(PathBuf, PathBuf, Vec<(String, String)>), String> {
    let p = report
        .packages
        .iter()
        .find(|p| p.name == package || p.name.ends_with(&format!("/{package}")))
        .ok_or_else(|| format!("{package}: not in the report"))?;
    let r = p.reference.first().ok_or("no reference build")?;
    let s = p.slean.first().ok_or("no slean build")?;
    let tree = r.tree.clone().filter(|t| t.is_dir()).ok_or(
        "the reference's build tree is gone: rerun the package with --fresh-reference --keep-trees",
    )?;
    // trees/<key>/reference-<n> was built at work/<key>.
    let key = tree
        .parent()
        .and_then(|k| k.file_name())
        .ok_or("bad tree path")?;
    let cache = tree
        .parent()
        .and_then(|k| k.parent())
        .and_then(|t| t.parent())
        .ok_or("bad tree path")?;
    let work = cache.join("work").join(key);
    // Modules whose outputs differ, then those only the reference wrote (slean's compile failed,
    // or never ran after a failure upstream: those compile alone as the reference's and are
    // skipped).
    let (mut differ, only_reference, _) =
        super::compare::output_differences(&r.outputs, &s.outputs);
    differ.extend(only_reference);
    Ok((tree, work, differing_modules(&differ)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 041 FR8: a traced compilation moves off the runner's per-run toolchain directory
    /// (its run may still be building with it) to the bisection's own, in its arguments,
    /// LEAN_PATH and setup file.
    #[test]
    fn bisection_never_uses_a_runs_toolchain_directory() {
        let d = std::env::temp_dir().join(format!("slean-privatize-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let setup = d.join("M.setup.json");
        std::fs::write(
            &setup,
            "{\"plugins\":[\"/c/toolchain/42/lib/lean/libLake_shared.so\"]}",
        )
        .unwrap();
        let mut c = Compile {
            module: "M".into(),
            lean_path: "/c/toolchain/42/lib/lean:/w/.lake/build/lib/lean".into(),
            args: vec![
                "M.lean".into(),
                "--setup".into(),
                setup.to_string_lossy().to_string(),
            ],
            toolchain: PathBuf::from("/c/toolchain/42"),
        };
        privatize(&mut c).unwrap();
        let mine = format!("/c/toolchain/bisect-{}", std::process::id());
        assert_eq!(c.toolchain, PathBuf::from(&mine));
        assert!(c.lean_path.starts_with(&mine));
        assert!(std::fs::read_to_string(&setup).unwrap().contains(&mine));
        assert!(!std::fs::read_to_string(&setup).unwrap().contains("/42/"));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 041 FR8: a module's compilation is read from its trace and its outputs redirected;
    /// the differing modules are named from the differing outputs.
    #[test]
    fn bisection_replays_the_traced_compilation() {
        let t = r#"{"depHash":"1","log":[{"message":".> LEAN_PATH=/w/.lake/build/lib/lean /tc/bin/lean /w/A/B.lean -o /w/.lake/build/lib/lean/A/B.olean -i /w/.lake/build/lib/lean/A/B.ilean -c /w/.lake/build/ir/A/B.c --setup /w/.lake/build/ir/A/B.setup.json --json","level":"trace"}]}"#;
        let c = compile_of_trace("A.B", t).unwrap();
        assert_eq!(c.lean_path, "/w/.lake/build/lib/lean");
        assert_eq!(c.args[0], "/w/A/B.lean");
        let (args, files) = redirect(&c.args, Path::new("/s"));
        assert!(args.contains(&"/s/out-o".to_string()) && args.contains(&"/s/out-c".to_string()));
        assert!(args.contains(&"/w/.lake/build/ir/A/B.setup.json".to_string()));
        assert_eq!(files.len(), 5);
        assert_eq!(
            original_outputs(&c.args)[2].1,
            Path::new("/w/.lake/build/lib/lean/A/B.olean.private")
        );
        assert!(compile_of_trace("A.B", r#"{"log":[]}"#).is_err());
        let d = differing_modules(&[
            ".lake/build/lib/lean/A/B.olean.private".into(),
            ".lake/build/lib/lean/A/B.olean.private.hash".into(),
            ".lake/build/lib/lean/A/B.trace".into(),
            ".lake/packages/x/.lake/build/lib/lean/X/Y.olean".into(),
            ".lake/build/ir/A/C.c".into(),
            ".lake/build/ir/A/C.c.o.export".into(),
        ]);
        assert_eq!(
            d,
            [
                (".lake/build".to_string(), "A.B".to_string()),
                (
                    ".lake/packages/x/.lake/build".to_string(),
                    "X.Y".to_string()
                ),
                (".lake/build".to_string(), "A.C".to_string()),
            ]
        );
    }
}

#[cfg(test)]
mod all_rust_tests {
    /// spec 041 FR8: a toolchain whose build stamp says it is linked all-Rust cannot have its
    /// ports bisected (SLEAN_RUST switches nothing); a hybrid or unstamped one can.
    #[test]
    fn all_rust_toolchains_cannot_bisect_ports() {
        let dir = std::env::temp_dir().join(format!("corpus-allrust-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("bin")).unwrap();
        let lean = dir.join("bin").join("lean");
        std::fs::write(&lean, "").unwrap();
        assert!(!super::all_rust(&lean));
        std::fs::write(
            dir.join("slean-build.json"),
            r#"{"commit":"x","link":"hybrid"}"#,
        )
        .unwrap();
        assert!(!super::all_rust(&lean));
        std::fs::write(
            dir.join("slean-build.json"),
            r#"{"commit":"x","link":"all-rust"}"#,
        )
        .unwrap();
        assert!(super::all_rust(&lean));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
