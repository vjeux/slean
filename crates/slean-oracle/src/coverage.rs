//! Coverage-based test selection (PORT-DESIGN.md 5: while writing, "a smoke run of a few hundred
//! tests, chosen by which code the change reaches").
//!
//! - `cargo xtask slean --coverage` builds a slean whose compiled Lean code records the functions
//!   each process enters (crates/slean-coverage writes them to `$SLEAN_INTERNAL_COVERAGE_DIR/<pid>.cov`).
//! - `cargo xtask oracle coverage --slean <that toolchain>/bin/lean` runs Lean's test suite with
//!   it, each test's processes writing to the test's own directory, then builds the index: for
//!   each Lean module, the tests that enter any of its compiled functions.
//! - `--affected MODULES` or `--affected-by REV` on any corpus built from Lean's tests then runs
//!   only the tests that reach those modules (`--affected-by` reads the Lean source files named
//!   in the comments of the Rust files changed since REV: a port names its Lean file).

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The directory name of an item's coverage files.
pub fn item_key(id: &str) -> String {
    let mut k = crate::hash::KeyBuilder::new("coverage-item");
    k.str(id);
    k.finish().hex()
}

/// The directory of the baseline runs' coverage files (see [`baseline_runs`]).
pub const BASELINE: &str = "baseline";

/// An executable's file name (`lean`, `lake`): the key of its baseline.
fn exe_name(exe: &str) -> String {
    Path::new(exe)
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_default()
}

/// The baseline: processes that do nothing but start, import `Init` (an empty file), import
/// `Lean`, and start Lake. Their functions are reached by every test, so they select none.
/// Writes their coverage to `<runs>/baseline/`.
pub fn baseline_runs(runs: &Path, lean: &Path, lake: &Path) -> Result<(), String> {
    let dir = runs.join(BASELINE);
    let scratch = runs.join("baseline-src");
    std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    std::fs::write(scratch.join("Empty.lean"), "").map_err(|e| e.to_string())?;
    std::fs::write(scratch.join("ImportLean.lean"), "import Lean\n").map_err(|e| e.to_string())?;
    let runs_of: [(&Path, &[&str]); 3] = [
        (lean, &["Empty.lean"]),
        (lean, &["ImportLean.lean"]),
        (lake, &["--version"]),
    ];
    for (bin, args) in runs_of {
        let o = Command::new(bin)
            .args(args)
            .current_dir(&scratch)
            .env("SLEAN_INTERNAL_COVERAGE_DIR", &dir)
            .output()
            .map_err(|e| format!("{}: {e}", bin.display()))?;
        if !o.status.success() {
            return Err(format!(
                "baseline run `{} {}` failed: {}",
                bin.display(),
                args.join(" "),
                String::from_utf8_lossy(&o.stderr).trim()
            ));
        }
    }
    Ok(())
}

/// For each Lean module, the tests that reach its compiled code.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Index {
    /// The instrumented slean binary's hash.
    pub binary: String,
    /// Seconds since the epoch at which the index was built.
    pub created: u64,
    /// The corpus run.
    pub corpus: String,
    /// The tests whose processes wrote coverage, indexed by `modules`.
    pub test_ids: Vec<String>,
    /// Tests run with no coverage written (crashed, timed out, or slean not run).
    pub without_coverage: Vec<String>,
    /// Module → (test index, number of the module's functions the test reaches beyond the
    /// baseline), by test index.
    pub modules: BTreeMap<String, Vec<(u32, u32)>>,
}

/// A selection of tests by the modules they reach.
pub struct Selection {
    pub tests: BTreeSet<String>,
    /// The modules that matched.
    pub modules: Vec<String>,
    /// How many tests reach them, before `max`.
    pub reaching: usize,
}

impl Index {
    pub fn path(work: &Path) -> PathBuf {
        work.join("coverage").join("index.json")
    }

    pub fn load(work: &Path) -> Result<Index, String> {
        let p = Self::path(work);
        let text = std::fs::read_to_string(&p).map_err(|e| {
            format!(
                "{}: {e} (build it with `cargo xtask slean --coverage`, then `cargo xtask oracle coverage --slean target/slean-coverage-toolchain/bin/lean`)",
                p.display()
            )
        })?;
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", p.display()))
    }

    /// The tests that reach any module matching `patterns` (a module name, or a prefix ending
    /// in `*`). With more than `max`, the `max` that reach the most of those modules' functions
    /// (ties by id), so a central module still gets a few hundred of its most thorough tests.
    pub fn select(&self, patterns: &[String], max: usize) -> Selection {
        let mut score: BTreeMap<u32, u64> = BTreeMap::new();
        let mut modules = vec![];
        for (m, ts) in &self.modules {
            let hit = patterns.iter().any(|p| match p.strip_suffix('*') {
                Some(prefix) => m.starts_with(prefix),
                None => m == p,
            });
            if hit {
                modules.push(m.clone());
                for &(t, n) in ts {
                    *score.entry(t).or_default() += n as u64;
                }
            }
        }
        let reaching = score.len();
        let mut ranked: Vec<(u32, u64)> = score.into_iter().collect();
        ranked.sort_by(|a, b| {
            b.1.cmp(&a.1)
                .then_with(|| self.test_ids[a.0 as usize].cmp(&self.test_ids[b.0 as usize]))
        });
        let tests = ranked
            .into_iter()
            .take(max)
            .map(|(t, _)| self.test_ids[t as usize].clone())
            .collect();
        Selection {
            tests,
            modules,
            reaching,
        }
    }
    /// Like [`Index::select`], ranking the tests by the modules' functions they reach per second
    /// of their run time (`seconds`, from a plain run; unknown ones count 60 s): the landing
    /// gate's check pass, where check mode multiplies a test's cost, wants the most coverage for
    /// the least time.
    pub fn select_cheap(
        &self,
        patterns: &[String],
        max: usize,
        seconds: &BTreeMap<String, f64>,
    ) -> Selection {
        let mut all = self.select(patterns, usize::MAX);
        let mut score: BTreeMap<String, u64> = BTreeMap::new();
        for (m, ts) in &self.modules {
            if all.modules.contains(m) {
                for &(t, n) in ts {
                    *score.entry(self.test_ids[t as usize].clone()).or_default() += n as u64;
                }
            }
        }
        let rate = |id: &String| {
            score.get(id).copied().unwrap_or(0) as f64
                / (1.0 + seconds.get(id).copied().unwrap_or(60.0))
        };
        let mut ranked: Vec<String> = all.tests.iter().cloned().collect();
        ranked.sort_by(|a, b| {
            rate(b)
                .partial_cmp(&rate(a))
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| a.cmp(b))
        });
        ranked.truncate(max);
        all.tests = ranked.into_iter().collect();
        all
    }
}

/// The Lean modules named in the comments of the Rust files changed since `rev` (a port's
/// comment names its Lean source file, e.g. `Lean/Meta/SynthInstance.lean`).
pub fn modules_changed_since(repo: &Path, rev: &str) -> Result<Vec<String>, String> {
    let o = Command::new("git")
        .args(["diff", "--name-only", &format!("{rev}...HEAD")])
        .current_dir(repo)
        .output()
        .map_err(|e| format!("git diff: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "git diff --name-only {rev}...HEAD: {}",
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    let mut out = BTreeSet::new();
    for f in String::from_utf8_lossy(&o.stdout).lines() {
        if !f.ends_with(".rs") {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(repo.join(f)) else {
            continue;
        };
        for line in text.lines().filter(|l| l.trim_start().starts_with("//")) {
            out.extend(lean_files_in(line));
        }
    }
    Ok(out.into_iter().collect())
}

/// `Lean/Meta/SynthInstance.lean` → `Lean.Meta.SynthInstance`, for each such path in `line`.
fn lean_files_in(line: &str) -> Vec<String> {
    let mut out = vec![];
    for root in ["Init/", "Std/", "Lean/", "Lake/"] {
        let mut rest = line;
        while let Some(i) = rest.find(root) {
            let tail = &rest[i..];
            let end = tail
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '/' || c == '_' || c == '.'))
                .unwrap_or(tail.len());
            // A sentence's full stop is not part of the path.
            let path = tail[..end].trim_end_matches('.');
            if let Some(stem) = path.strip_suffix(".lean") {
                // A letter or digit before the root means it ends a longer name ("MyLean/"); a
                // `/` is fine ("src/Lean/…").
                let starts = i == 0
                    || !rest[..i]
                        .chars()
                        .last()
                        .is_some_and(|c| c.is_ascii_alphanumeric());
                if starts {
                    out.push(stem.replace('/', "."));
                }
            }
            rest = &tail[root.len()..];
        }
    }
    out
}

/// Function symbols of an executable or object: name → address, from `nm --defined-only`.
fn nm(files: &[PathBuf]) -> Result<Vec<(PathBuf, u64, String)>, String> {
    let mut out = vec![];
    for chunk in files.chunks(500) {
        let o = Command::new("nm")
            .arg("--defined-only")
            .arg("-A")
            .args(chunk)
            .output()
            .map_err(|e| format!("nm: {e}"))?;
        for line in String::from_utf8_lossy(&o.stdout).lines() {
            // `<file>:<address> <type> <name>`
            let mut parts = line.split_whitespace();
            let (Some(first), Some(ty), Some(name)) = (parts.next(), parts.next(), parts.next())
            else {
                continue;
            };
            let Some((file, addr)) = first.rsplit_once(':') else {
                continue;
            };
            if !matches!(ty, "T" | "t" | "W" | "w") {
                continue;
            }
            if let Ok(a) = u64::from_str_radix(addr, 16) {
                out.push((PathBuf::from(file), a, name.to_string()));
            }
        }
    }
    Ok(out)
}

/// Symbol → Lean module, from the objects of the coverage build (`<out>/obj/<Pkg>/…/<M>.o`, the
/// module being the path below `obj/`). Symbols defined in several objects (`lean.h`'s inline
/// functions, compiled into every module) belong to no module.
fn symbol_modules(obj_dir: &Path) -> Result<HashMap<String, String>, String> {
    let mut objects = vec![];
    collect_objects(obj_dir, &mut objects);
    let mut owners: HashMap<String, Option<String>> = HashMap::new();
    for (file, _, name) in nm(&objects)? {
        let Ok(rel) = file.strip_prefix(obj_dir) else {
            continue;
        };
        let module = rel.with_extension("").to_string_lossy().replace('/', ".");
        owners
            .entry(name)
            .and_modify(|m| {
                if m.as_deref() != Some(module.as_str()) {
                    *m = None;
                }
            })
            .or_insert(Some(module));
    }
    Ok(owners
        .into_iter()
        .filter_map(|(s, m)| m.map(|m| (s, m)))
        .collect())
}

fn collect_objects(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            collect_objects(&p, out);
        } else if p.extension().is_some_and(|x| x == "o") {
            out.push(p);
        }
    }
}

/// Builds the index from the coverage files under `runs` (one directory per item, named by
/// [`item_key`]), the objects of the coverage build under `obj_dir`, for the items `ids`.
pub fn build_index(
    runs: &Path,
    obj_dir: &Path,
    ids: &[String],
    corpus: &str,
    binary: &str,
) -> Result<Index, String> {
    // What every process reaches whatever it does (module initializers run at startup, the
    // import of `Init` and of `Lean`, Lake's start): the baseline runs' functions, per
    // executable, count for no test.
    let mut baseline: HashMap<String, std::collections::HashSet<u64>> = HashMap::new();
    if let Ok(entries) = std::fs::read_dir(runs.join(BASELINE)) {
        for e in entries.flatten() {
            let Ok(text) = std::fs::read_to_string(e.path()) else {
                continue;
            };
            let mut lines = text.lines();
            let Some(exe) = lines.next().and_then(|l| l.strip_prefix("exe ")) else {
                continue;
            };
            // By name: the tests run copies of the same binaries from other directories.
            let set = baseline.entry(exe_name(exe)).or_default();
            set.extend(lines.filter_map(|l| u64::from_str_radix(l.trim(), 16).ok()));
        }
    }
    if baseline.is_empty() {
        return Err(format!(
            "no baseline coverage under {}",
            runs.join(BASELINE).display()
        ));
    }
    let modules_of = symbol_modules(obj_dir)?;
    if modules_of.is_empty() {
        return Err(format!(
            "no symbols in the objects under {} (is it the coverage build's obj directory?)",
            obj_dir.display()
        ));
    }
    // Per executable: address → symbol.
    let mut tables: HashMap<String, HashMap<u64, String>> = HashMap::new();
    let mut index = Index {
        binary: binary.to_string(),
        created: std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0),
        corpus: corpus.to_string(),
        ..Index::default()
    };
    let mut per_module: BTreeMap<String, Vec<(u32, u32)>> = BTreeMap::new();
    for id in ids {
        let dir = runs.join(item_key(id));
        let Ok(entries) = std::fs::read_dir(&dir) else {
            index.without_coverage.push(id.clone());
            continue;
        };
        // Distinct functions reached beyond the baseline, by module.
        let mut reached: HashMap<&str, u32> = HashMap::new();
        let mut seen: std::collections::HashSet<(String, u64)> = std::collections::HashSet::new();
        let mut any = false;
        let mut texts = vec![];
        for e in entries.flatten() {
            if e.path().extension().is_some_and(|x| x == "cov") {
                if let Ok(t) = std::fs::read_to_string(e.path()) {
                    texts.push(t);
                }
            }
        }
        for text in &texts {
            let mut lines = text.lines();
            let Some(exe) = lines.next().and_then(|l| l.strip_prefix("exe ")) else {
                continue;
            };
            if !tables.contains_key(exe) {
                let table = nm(&[PathBuf::from(exe)])?
                    .into_iter()
                    .map(|(_, a, n)| (a, n))
                    .collect();
                tables.insert(exe.to_string(), table);
            }
            let table = &tables[exe];
            let name = exe_name(exe);
            let skip = baseline.get(&name);
            any = true;
            for l in lines {
                let Ok(off) = u64::from_str_radix(l.trim(), 16) else {
                    continue;
                };
                if skip.is_some_and(|s| s.contains(&off)) || !seen.insert((name.clone(), off)) {
                    continue;
                }
                if let Some(m) = table.get(&off).and_then(|s| modules_of.get(s)) {
                    *reached.entry(m.as_str()).or_default() += 1;
                }
            }
        }
        if !any {
            index.without_coverage.push(id.clone());
            continue;
        }
        let t = index.test_ids.len() as u32;
        index.test_ids.push(id.clone());
        for (m, n) in reached {
            per_module.entry(m.to_string()).or_default().push((t, n));
        }
    }
    index.modules = per_module;
    Ok(index)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_files_in_comments() {
        assert_eq!(
            lean_files_in("// crates/slean-meta/src/infer_type.rs  (Lean/Meta/InferType.lean)"),
            vec!["Lean.Meta.InferType".to_string()]
        );
        assert_eq!(
            lean_files_in("//! Port of src/Lean/Elab/Deriving/SizeOf.lean and Init/Prelude.lean."),
            vec![
                "Init.Prelude".to_string(),
                "Lean.Elab.Deriving.SizeOf".to_string()
            ]
        );
        // Not a path's start: the root is the end of a longer name.
        assert!(lean_files_in("// see MyLean/Foo.lean").is_empty());
        assert!(lean_files_in("// no path here, Lean/Meta is a directory").is_empty());
    }

    #[test]
    fn select_by_name_and_prefix_with_a_cap() {
        let mut idx = Index {
            test_ids: vec!["a".into(), "b".into(), "c".into(), "d".into()],
            ..Index::default()
        };
        idx.modules
            .insert("Lean.Meta.SynthInstance".into(), vec![(0, 5), (1, 50)]);
        idx.modules.insert("Lean.Meta.Basic".into(), vec![(2, 1)]);
        idx.modules.insert("Lean.Elab.Term".into(), vec![(3, 7)]);
        let s = idx.select(&["Lean.Meta.*".into()], 100);
        assert_eq!((s.tests.len(), s.modules.len(), s.reaching), (3, 2, 3));
        let s = idx.select(&["Lean.Elab.Term".into()], 100);
        assert_eq!(
            s.tests.into_iter().collect::<Vec<_>>(),
            vec!["d".to_string()]
        );
        // Capped: the tests reaching the most of the modules' functions.
        let s = idx.select(&["Lean.Meta.*".into()], 2);
        assert_eq!(
            (s.tests.into_iter().collect::<Vec<_>>(), s.reaching),
            (vec!["a".to_string(), "b".to_string()], 3)
        );
        // spec 004 FR2: the gate's check pass prefers coverage per second: b reaches the most but
        // takes 100 s; a (5 functions in 1 s) and c (1 in 0 s) come first.
        let secs = BTreeMap::from([
            ("a".to_string(), 1.0),
            ("b".to_string(), 100.0),
            ("c".to_string(), 0.0),
        ]);
        let s = idx.select_cheap(&["Lean.Meta.*".into()], 2, &secs);
        assert_eq!(
            (s.tests.into_iter().collect::<Vec<_>>(), s.reaching),
            (vec!["a".to_string(), "c".to_string()], 3)
        );
    }
}
