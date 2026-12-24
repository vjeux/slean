//! The tests of the Lean Kernel Arena (https://github.com/leanprover/lean-kernel-arena):
//! exports with an expected verdict, for `leanchecker --from-export`.
//!
//! The exports are built the way the arena's own harness (`lka.py build-test`) builds them,
//! with the arena's own toolchain (its `tests/lean-toolchain`: v4.36.0 at [`REV`], whose results
//! hold the expected exports), which is the reference when it names the branch's release:
//! - `file`: a checked-in export;
//! - `leanfile`: the file as module `Test` of a trivial Lake project, built with
//!   `lake build Test` and exported with `lake env leanexport Test [-- <export-decls>]`;
//! - `module` (from `dir` or from `url` at `rev`, after `pre-build`): `lake build <module>`,
//!   then `lake env leanexport <module> [-- <export-decls>]`;
//! - `run` with `multiple` (the tutorial): its commands, which write `good/*.ndjson`
//!   (expected to be accepted) and `bad/*.ndjson` (expected to be rejected) to `$OUT`.
//!
//! `run` and `pre-build` are shell commands of the arena's test definitions; they run with
//! `sh -c`, as in `lka.py`.

use super::{Corpus, Options, Prepared};
use crate::corpus::{Ctx, Item, KernelTask, Outcome, Task};
use crate::fetch;
use crate::hash::KeyBuilder;
use crate::pool::{self, Job};
use crate::process::{self, Spec};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const URL: &str = "https://github.com/leanprover/lean-kernel-arena";
/// The arena's master on 7 December 2026.
pub const REV: &str = "7ef9802f71c75ed65b098d8a5bb7633e16c0b6a1";
/// Bump to rebuild every export after a change to how exports are built.
const BUILD_VERSION: u64 = 1;
/// Time limit of a checker on a test that sets none.
const DEFAULT_TIMEOUT: u64 = 600;

pub struct Arena;

#[derive(Deserialize, Clone, Debug)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct TestDef {
    #[allow(dead_code)]
    description: Option<String>,
    url: Option<String>,
    #[serde(rename = "ref")]
    #[allow(dead_code)]
    ref_: Option<String>,
    rev: Option<String>,
    dir: Option<String>,
    file: Option<String>,
    leanfile: Option<String>,
    module: Option<String>,
    run: Option<String>,
    pre_build: Option<String>,
    export_decls: Option<Vec<String>>,
    outcome: Option<String>,
    #[allow(dead_code)]
    compare_perf: Option<bool>,
    #[allow(dead_code)]
    skip_on_ci: Option<bool>,
    timeout: Option<u64>,
    multiple: Option<bool>,
}

#[derive(Clone, Debug)]
struct Test {
    /// Path of the YAML file under `tests/`, without `.yaml` (`bugs/orphan-rec`).
    name: String,
    def: TestDef,
    yaml: PathBuf,
}

fn outcome(s: Option<&str>, name: &str) -> Result<Outcome, String> {
    match s {
        Some("accept") => Ok(Outcome::Accept),
        Some("reject") => Ok(Outcome::Reject),
        Some("either") => Ok(Outcome::Either),
        Some(o) => Err(format!("arena test {name}: unknown outcome {o:?}")),
        None => Err(format!("arena test {name}: no outcome")),
    }
}

fn read_tests(root: &Path) -> Result<Vec<Test>, String> {
    let tests_dir = root.join("tests");
    let mut files = vec![];
    fetch::files_under(&tests_dir, Path::new(""), &[], &mut files)?;
    let mut tests = vec![];
    for f in files {
        if f.extension().is_none_or(|e| e != "yaml") {
            continue;
        }
        let yaml = tests_dir.join(&f);
        let text =
            std::fs::read_to_string(&yaml).map_err(|e| format!("{}: {e}", yaml.display()))?;
        let def: TestDef =
            yaml_serde::from_str(&text).map_err(|e| format!("{}: {e}", yaml.display()))?;
        let name = f.with_extension("").to_string_lossy().to_string();
        tests.push(Test { name, def, yaml });
    }
    Ok(tests)
}

/// How a test's export is produced; tests with equal `BuildKey`s share one build.
fn build_kind(t: &Test) -> &'static str {
    let d = &t.def;
    if d.file.is_some() {
        "file"
    } else if d.leanfile.is_some() {
        "leanfile"
    } else if d.module.is_some() {
        "module"
    } else if d.run.is_some() {
        "run"
    } else {
        "unknown"
    }
}

impl Corpus for Arena {
    fn name(&self) -> &'static str {
        "arena"
    }

    fn description(&self) -> &'static str {
        "the Lean Kernel Arena's tests: kernel verdicts on exports (leanchecker --from-export)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let root = ctx.work.join("src").join("lean-kernel-arena");
        fetch::git_checkout(URL, REV, &root, &ctx.logs)?;
        let tests = read_tests(&root)?;
        let mut notes = vec![];
        let mut selected = vec![];
        let mut skipped_remote = vec![];
        for t in tests {
            let kind = build_kind(&t);
            if kind == "unknown" {
                return Err(format!(
                    "arena test {}: no file, leanfile, module or run",
                    t.name
                ));
            }
            // A test is selected if it, or (for the tutorial) any of its sub-tests, can match.
            if !opts.selects(&t.name) && t.def.multiple != Some(true) {
                continue;
            }
            if t.def.url.is_some() && !opts.full {
                skipped_remote.push(t.name.clone());
                continue;
            }
            selected.push(t);
        }
        if !skipped_remote.is_empty() {
            notes.push(format!(
                "{} arena tests from other repositories are left out without --full: {}",
                skipped_remote.len(),
                skipped_remote.join(", ")
            ));
        }
        // Group the tests by build, so that tests exporting different declarations of one
        // project build it once.
        let mut groups: BTreeMap<String, Vec<Test>> = BTreeMap::new();
        for t in selected {
            let key = group_key(ctx, &root, &t)?;
            groups.entry(key).or_default().push(t);
        }
        let out_root = ctx.work.join("arena").join("exports");
        let jobs: Vec<Job<(String, Vec<Test>)>> = groups
            .into_iter()
            .map(|(k, ts)| {
                let cost = if ts[0].def.url.is_some() { 1000.0 } else { 1.0 };
                Job {
                    item: (k, ts),
                    cost,
                    serial: false,
                    long: false,
                }
            })
            .collect();
        let results = pool::run("arena exports", jobs, ctx.jobs, |(key, ts)| {
            build_group(ctx, &root, key, ts, &out_root)
        });
        let mut items = vec![];
        let mut errors = vec![];
        for r in results {
            match r {
                Ok(mut v) => items.append(&mut v),
                Err(e) => errors.push(e),
            }
        }
        if !errors.is_empty() {
            return Err(format!(
                "{} arena export(s) could not be built:\n{}",
                errors.len(),
                errors.join("\n")
            ));
        }
        items.retain(|i: &Item| opts.selects(&i.id));
        items.sort_by(|a, b| a.id.cmp(&b.id));
        // Every export must be the arena's own, byte for byte.
        let expected = arena_exports();
        let mut checked = 0;
        let mut mismatches = vec![];
        for i in &items {
            let Task::Kernel(k) = &i.task else { continue };
            let Some((sha, _)) = expected.get(i.id.as_str()) else {
                mismatches.push(format!("{}: not in the arena's results", i.id));
                continue;
            };
            let mine = sha256_cached(&k.export)?;
            checked += 1;
            if mine != *sha {
                mismatches.push(format!(
                    "{}: sha256 {mine}, the arena's {sha} ({})",
                    i.id,
                    k.export.display()
                ));
            }
        }
        if !mismatches.is_empty() {
            return Err(format!(
                "{} of {checked} arena exports differ from the arena's own (its results at {}):\n{}",
                mismatches.len(),
                &REV[..7],
                mismatches.join("\n")
            ));
        }
        notes.push(format!(
            "all {checked} exports are byte for byte the arena's own (sha256 as in its results at {})",
            &REV[..7]
        ));
        Ok(Prepared {
            items,
            script_tree: None,
            notes,
        })
    }
}

/// The arena's exports at `REV`: test → (sha256, Lean version), from its published results
/// (`results.json` of the arena's run at that revision: `name`, `sha256`, `lean4export_version`
/// and `lean_version` of every test).
fn arena_exports() -> BTreeMap<&'static str, (&'static str, &'static str)> {
    include_str!("../../data/arena-7ef9802-exports.tsv")
        .lines()
        .filter_map(|l| {
            let mut f = l.split('\t');
            Some((f.next()?, (f.next()?, f.nth(1)?)))
        })
        .collect()
}

/// The sha256 of a file, remembered next to it (`<file>.sha256`, valid while the file is not
/// newer than it).
fn sha256_cached(path: &Path) -> Result<String, String> {
    use sha2::{Digest, Sha256};
    let memo = PathBuf::from(format!("{}.sha256", path.display()));
    let mtime = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
    if let (Some(a), Some(b)) = (mtime(path), mtime(&memo))
        && a <= b
        && let Ok(s) = std::fs::read_to_string(&memo)
    {
        return Ok(s.trim().to_string());
    }
    let mut f = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut h = Sha256::new();
    std::io::copy(&mut f, &mut h).map_err(|e| format!("{}: {e}", path.display()))?;
    let s = format!("{:x}", h.finalize());
    // A memo next to a file of the arena's checkout would dirty it; those are not memoized.
    if !path
        .components()
        .any(|c| c.as_os_str() == "lean-kernel-arena")
    {
        crate::cache::write_atomic(&memo, s.as_bytes())?;
    }
    Ok(s)
}

/// Identity of the build a test needs: its kind and every input of the build.
fn group_key(ctx: &Ctx, root: &Path, t: &Test) -> Result<String, String> {
    let d = &t.def;
    let mut k = KeyBuilder::new("arena-build");
    k.u64(BUILD_VERSION)
        .hash(ctx.reference_id)
        .str(build_kind(t));
    match build_kind(t) {
        "file" => {
            // No build: one group per test.
            k.str(&t.name);
        }
        "leanfile" => {
            k.hash(ctx.file_hash(&root.join(d.leanfile.as_ref().unwrap()))?);
            k.file(&root.join("tests").join("lean-toolchain"))?;
        }
        _ => {
            if let Some(dir) = &d.dir {
                let mut files = vec![];
                fetch::files_under(root, Path::new(dir), &[".lake"], &mut files)?;
                for f in files {
                    k.str(&f.to_string_lossy());
                    k.hash(ctx.file_hash(&root.join(&f))?);
                }
            }
            for s in [&d.url, &d.rev, &d.pre_build, &d.module, &d.run] {
                k.str(s.as_deref().unwrap_or(""));
            }
            if d.run.is_some() {
                // A `run` test builds and exports in one step: one group per test.
                k.str(&t.name);
            }
        }
    }
    Ok(k.finish().hex())
}

fn export_path(out_root: &Path, name: &str) -> PathBuf {
    out_root.join(format!("{name}.ndjson"))
}

fn timeout(t: &Test) -> Duration {
    Duration::from_secs(t.def.timeout.unwrap_or(DEFAULT_TIMEOUT))
}

fn item(id: String, export: PathBuf, expected: Outcome, timeout: Duration) -> Item {
    let cost = std::fs::metadata(&export)
        .map(|m| m.len() as f64 / 1e7)
        .unwrap_or(1.0);
    Item {
        id,
        task: Task::Kernel(KernelTask {
            export,
            expected,
            timeout,
        }),
        cost,
        serial: false,
    }
}

/// Builds (or reuses) the exports of one group of tests and returns their items.
fn build_group(
    ctx: &Ctx,
    root: &Path,
    key: &str,
    tests: &[Test],
    out_root: &Path,
) -> Result<Vec<Item>, String> {
    let first = &tests[0];
    let kind = build_kind(first);
    if kind == "file" {
        let t = first;
        let export = root.join(t.def.file.as_ref().unwrap());
        return Ok(vec![item(
            t.name.clone(),
            export,
            outcome(t.def.outcome.as_deref(), &t.name)?,
            timeout(t),
        )]);
    }
    // Every test of the group is up to date if its marker holds the group's key combined with
    // the test's own definition (which says what to export), and its export exists.
    let marker = |t: &Test| out_root.join(format!("{}.key", t.name));
    let test_key = |t: &Test| -> Result<String, String> {
        Ok(KeyBuilder::new("arena-test")
            .str(key)
            .hash(ctx.file_hash(&t.yaml)?)
            .finish()
            .hex())
    };
    let mut up_to_date = true;
    for t in tests {
        let k = test_key(t)?;
        up_to_date &= std::fs::read_to_string(marker(t)).is_ok_and(|s| s.trim() == k)
            && if t.def.multiple == Some(true) {
                out_root.join(&t.name).is_dir()
            } else {
                export_path(out_root, &t.name).is_file()
            };
    }
    if !up_to_date {
        let src = ctx.work.join("arena").join("build").join(&key[..16]);
        let logs = ctx.logs.join("arena-build").join(&key[..16]);
        std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
        fetch::remove_tree(&src)?;
        setup_source(root, first, &src, &logs)?;
        let tools = build_tools(ctx, &src, &logs)?;
        let tool = |name: &str, dir: &Path| {
            crate::toolchain::clean_env(Spec::new(tools.bin.join(name), dir))
                .env("PATH", path_with(&tools.bin))
        };
        if let Some(pre) = &first.def.pre_build {
            let spec = crate::toolchain::clean_env(Spec::new("sh", &src))
                .arg("-c")
                .arg(pre)
                .env("PATH", path_with(&tools.bin))
                .timeout(Duration::from_secs(4 * 3600));
            process::run_checked(
                &spec,
                &logs.join("pre-build.log"),
                &format!("pre-build of {}", first.name),
            )?;
        }
        if kind == "run" {
            let t = first;
            let out = out_root.join(&t.name);
            let tmp = out_root.join(format!("{}.tmp", t.name));
            fetch::remove_tree(&tmp)?;
            std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
            let spec = crate::toolchain::clean_env(Spec::new("sh", &src))
                .arg("-c")
                .arg(t.def.run.as_ref().unwrap())
                .env("PATH", path_with(&tools.bin))
                .env("OUT", &tmp)
                .timeout(Duration::from_secs(4 * 3600));
            process::run_checked(&spec, &logs.join("run.log"), &format!("run of {}", t.name))?;
            if t.def.multiple != Some(true) {
                return Err(format!(
                    "arena test {}: `run` without `multiple` is not supported",
                    t.name
                ));
            }
            fetch::remove_tree(&out)?;
            std::fs::rename(&tmp, &out).map_err(|e| e.to_string())?;
        } else {
            let module = match kind {
                "leanfile" => "Test".to_string(),
                _ => first.def.module.clone().unwrap(),
            };
            process::run_checked(
                &tool("lake", &src)
                    .args(["build", module.as_str()])
                    .timeout(Duration::from_secs(8 * 3600)),
                &logs.join("build.log"),
                &format!("lake build {module} for {}", first.name),
            )?;
            for t in tests {
                let out = export_path(out_root, &t.name);
                std::fs::create_dir_all(out.parent().unwrap()).map_err(|e| e.to_string())?;
                let tmp = out.with_extension("ndjson.tmp");
                let mut spec = tool("lake", &src)
                    .arg("env")
                    .arg(&tools.leanexport)
                    .arg(&module)
                    .timeout(Duration::from_secs(8 * 3600));
                if let Some(decls) = &t.def.export_decls {
                    spec = spec.arg("--").args(decls);
                }
                let log = logs.join(format!("export-{}.log", t.name.replace('/', "-")));
                let o = process::run_split(&spec, &tmp, &log)?;
                if o.exit != process::Exit::Code(0) {
                    return Err(format!(
                        "leanexport for arena test {} failed ({}):\n{}",
                        t.name,
                        o.exit,
                        process::tail(&log, 30)
                    ));
                }
                std::fs::rename(&tmp, &out).map_err(|e| e.to_string())?;
            }
        }
        for t in tests {
            std::fs::create_dir_all(marker(t).parent().unwrap()).map_err(|e| e.to_string())?;
            std::fs::write(marker(t), test_key(t)?).map_err(|e| e.to_string())?;
        }
        fetch::remove_tree(&src)?;
    }
    let mut items = vec![];
    for t in tests {
        if t.def.multiple == Some(true) {
            let dir = out_root.join(&t.name);
            for (f, expected) in good_and_bad(&dir)? {
                let stem = f.file_stem().unwrap().to_string_lossy().to_string();
                items.push(item(format!("{}/{stem}", t.name), f, expected, timeout(t)));
            }
        } else {
            items.push(item(
                t.name.clone(),
                export_path(out_root, &t.name),
                outcome(t.def.outcome.as_deref(), &t.name)?,
                timeout(t),
            ));
        }
    }
    Ok(items)
}

/// spec 004 FR71: the exports that the commands of a test with several have written into `dir`: those in `good` are to be
/// accepted, those in `bad` refused. Without one of the two, or with nothing in it, that half would test nothing.
fn good_and_bad(dir: &Path) -> Result<Vec<(PathBuf, Outcome)>, String> {
    let mut all = Vec::new();
    for (sub, expected) in [("good", Outcome::Accept), ("bad", Outcome::Reject)] {
        let d = dir.join(sub);
        let entries = std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))?;
        let mut files: Vec<PathBuf> = entries
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|e| e == "ndjson"))
            .collect();
        if files.is_empty() {
            return Err(format!("{}: no export (*.ndjson) in it", d.display()));
        }
        files.sort();
        all.extend(files.into_iter().map(|f| (f, expected)));
    }
    Ok(all)
}

/// The tools a test's export is built with: the reference's, or, for a project pinned to
/// another toolchain, that toolchain's `lake` and an exporter for it, as `lka.py` does: the
/// toolchain's own `leanexport` (Lean v4.35.0 and later), else lean4export built with that
/// toolchain (at [`LEAN4EXPORT_REV`], version 3.1.0, as in the arena's results).
struct BuildTools {
    bin: PathBuf,
    leanexport: PathBuf,
}

/// lean4export's commit for toolchains without a bundled `leanexport`.
const LEAN4EXPORT_REV: &str = "26cd00e9c7aee06dffe313226ada0edafb58a717";

fn build_tools(ctx: &Ctx, src: &Path, logs: &Path) -> Result<BuildTools, String> {
    let tc = std::fs::read_to_string(src.join("lean-toolchain"))
        .unwrap_or_default()
        .trim()
        .to_string();
    if tc.is_empty() || tc == crate::toolchain::TOOLCHAIN || tc == crate::toolchain::TAG {
        return Ok(BuildTools {
            bin: ctx.reference.dir.join("bin"),
            leanexport: ctx.reference.bin("leanexport"),
        });
    }
    let full = if tc.contains(':') {
        tc.clone()
    } else {
        format!("leanprover/lean4:{tc}")
    };
    let dir = crate::toolchain::elan_home()
        .join("toolchains")
        .join(crate::toolchain::elan_dir_name(&full));
    if !dir.join("bin").join("lake").is_file() {
        let elan = crate::toolchain::elan_home().join("bin").join("elan");
        process::run_checked(
            &crate::toolchain::clean_env(Spec::new(&elan, src))
                .args(["toolchain", "install", full.as_str()])
                .timeout(Duration::from_secs(3600)),
            &logs.join("elan-install.log"),
            &format!("elan toolchain install {full}"),
        )?;
    }
    let bin = dir.join("bin");
    if bin.join("leanexport").is_file() {
        return Ok(BuildTools {
            leanexport: bin.join("leanexport"),
            bin,
        });
    }
    let le = ctx
        .work
        .join("arena")
        .join("lean4export")
        .join(crate::toolchain::elan_dir_name(&full));
    let exe = le
        .join(".lake")
        .join("build")
        .join("bin")
        .join("lean4export");
    if !exe.is_file() {
        fetch::git_checkout(
            "https://github.com/leanprover/lean4export",
            LEAN4EXPORT_REV,
            &le,
            logs,
        )?;
        std::fs::write(le.join("lean-toolchain"), format!("{full}\n"))
            .map_err(|e| e.to_string())?;
        process::run_checked(
            &crate::toolchain::clean_env(Spec::new(bin.join("lake"), &le))
                .arg("build")
                .env("PATH", path_with(&bin))
                .timeout(Duration::from_secs(3600)),
            &logs.join("lean4export-build.log"),
            &format!("lake build of lean4export for {full}"),
        )?;
    }
    Ok(BuildTools {
        bin,
        leanexport: exe,
    })
}

/// `PATH` with `bin` first.
fn path_with(bin: &Path) -> std::ffi::OsString {
    let mut p = std::ffi::OsString::from(bin);
    if let Some(rest) = std::env::var_os("PATH") {
        p.push(":");
        p.push(rest);
    }
    p
}

/// Makes `src` the source directory of a test, like `lka.py`'s `setup_source_directory`.
fn setup_source(root: &Path, t: &Test, src: &Path, logs: &Path) -> Result<(), String> {
    let d = &t.def;
    if let (Some(url), Some(rev)) = (&d.url, &d.rev) {
        // Projects pinned to another toolchain are built and exported with it, as the arena
        // does (see `BuildTools`).
        fetch::git_checkout(url, rev, src, logs)?;
    } else if let Some(dir) = &d.dir {
        fetch::copy_tree(&root.join(dir), src, &[".lake"])?;
    } else if let Some(file) = &d.leanfile {
        std::fs::create_dir_all(src).map_err(|e| e.to_string())?;
        std::fs::copy(root.join(file), src.join("Test.lean"))
            .map_err(|e| format!("{file}: {e}"))?;
        std::fs::copy(
            root.join("tests").join("lean-toolchain"),
            src.join("lean-toolchain"),
        )
        .map_err(|e| e.to_string())?;
        std::fs::write(
            src.join("lakefile.toml"),
            "name = \"test\"\n\n[[lean_lib]]\nname = \"Test\"",
        )
        .map_err(|e| e.to_string())?;
    } else {
        std::fs::create_dir_all(src).map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expected_exports_are_those_of_rev() {
        // The data file is named after the revision whose results it holds.
        assert!(REV.starts_with("7ef9802"));
        let e = arena_exports();
        assert_eq!(e.len(), 278);
        assert!(e.values().all(|(sha, _)| sha.len() == 64));
        assert_eq!(e["mathlib"].1, "4.36.0");
    }

    /// spec 004 FR71: a test with several exports has some to accept and some to refuse; without either, the run stops and
    /// says which directory it is.
    #[test]
    fn a_test_without_exports_to_refuse_is_an_error() {
        let dir = std::env::temp_dir().join(format!("oracle-good-and-bad-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (good, bad) = (dir.join("good"), dir.join("bad"));
        let said = || good_and_bad(&dir).map_err(|e| e.replace(&dir.display().to_string(), "T"));
        assert!(said().unwrap_err().starts_with("T/good: "));
        std::fs::create_dir_all(&good).unwrap();
        assert_eq!(
            said(),
            Err("T/good: no export (*.ndjson) in it".to_string())
        );
        std::fs::write(good.join("a.ndjson"), "").unwrap();
        assert!(said().unwrap_err().starts_with("T/bad: "));
        std::fs::create_dir_all(&bad).unwrap();
        std::fs::write(bad.join("notes.txt"), "").unwrap();
        assert_eq!(said(), Err("T/bad: no export (*.ndjson) in it".to_string()));
        std::fs::write(bad.join("c.ndjson"), "").unwrap();
        std::fs::write(bad.join("b.ndjson"), "").unwrap();
        let all = [
            (good.join("a.ndjson"), Outcome::Accept),
            (bad.join("b.ndjson"), Outcome::Reject),
            (bad.join("c.ndjson"), Outcome::Reject),
        ];
        assert_eq!(said(), Ok(all.to_vec()));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
