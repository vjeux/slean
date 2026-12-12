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

pub struct Bisect<'a> {
    pub reference_lean: PathBuf,
    pub slean_lean: PathBuf,
    pub cwd: &'a Path,
    pub scratch: &'a Path,
    pub jobs: usize,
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
        let dir = self.scratch.join(format!("{}-{tag}", c.module));
        remove(&dir)?;
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let (args, files) = redirect(&c.args, &dir);
        let mut own = vec![];
        if let Some(r) = rust {
            own.push(("SLEAN_RUST".to_string(), r.to_string()));
        }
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
            Duration::from_secs(3600),
        );
        let o = process::run(&spec, &dir.join("log.txt"))?;
        if o.exit == Exit::Timeout {
            return Err(format!("{}: timed out", c.module));
        }
        let h = hashes(&files);
        remove(&dir)?;
        Ok(h)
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
            let c = compile_of_trace(m, &text)?;
            let want = hashes(&original_outputs(&c.args));
            let again = b.run(&c, &b.reference_lean, None, "reference")?;
            if again != want {
                lines.push(format!("{m}: the reference compiles it differently from its own build (not deterministic): skipped"));
                continue;
            }
            let all = b.run(&c, &b.slean_lean, None, "slean")?;
            if all == want {
                lines.push(format!("{m}: slean compiles it alone as the reference does (the difference comes from its imports): skipped"));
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
        for c in confirmed {
            lines.push(format!(
                "{} breaks {} alone; with every other port on: {}",
                c.module,
                culprits
                    .iter()
                    .find(|x| x.module == c.module)
                    .map(|x| x.breaks.join(", "))
                    .unwrap_or_default(),
                if c.unconfirmed.is_empty() {
                    "confirmed".to_string()
                } else {
                    format!("NOT confirmed for {}", c.unconfirmed.join(", "))
                }
            ));
        }
        Ok(lines)
    })();
    let _ = remove(work);
    result
}

/// The ported modules slean reports (`--slean-ported`), Lake's left out (a compilation never
/// runs them).
pub fn ported_modules(slean_lean: &Path) -> Result<Vec<String>, String> {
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
            && !m.starts_with("Lake.")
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
    let (differ, _, _) = super::compare::output_differences(&r.outputs, &s.outputs);
    Ok((tree, work, differing_modules(&differ)))
}

#[cfg(test)]
mod tests {
    use super::*;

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
