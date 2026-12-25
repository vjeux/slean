//! spec 040 FR94: every module of a package's builds, classed by what each side's own log and
//! output files say of it. Lake prints a line for a module it built but none for one it restored
//! from its artifact cache, and a package pack (the CDN's) holds
//! many modules, so the files, and what the packs hold, count beside the log; a module none of them
//! names was not built, whatever the exit status says.

use super::compare::{DELETED, NormalizedLog, Side, block_head, lean_result};
use serde::{Deserialize, Serialize};
use slean_base::modname;
use slean_base::names::{self, Name, Part};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// The modules held by each package pack of a build (the CDN's `cdn.package.slean`), as Lean prints their names
/// ([`module`]), by the pack's content hash: the CDN's one pack is linked into every
/// package it serves. A pack that could not be read is left out.
pub type Packs = BTreeMap<String, Vec<String>>;

/// The package packs among a build's `outputs` in `tree`, read.
pub fn read_packs(tree: &Path, outputs: &BTreeMap<String, String>) -> Packs {
    let mut packs = Packs::new();
    for f in package_packs(outputs) {
        if packs.contains_key(&outputs[f]) {
            continue;
        }
        let names = slean_pack::install::open(&tree.join(f)).ok();
        let names = names.and_then(|p| slean_pack::adapter::module_names(&p).ok());
        match names {
            Some(n) => {
                packs.insert(outputs[f].clone(), n.iter().map(Name::to_string).collect());
            }
            None => eprintln!("corpus: {f}: a package pack that could not be read"),
        }
    }
    packs
}

/// How the name of a pack of several modules ends: the CDN's, and in old reports those that slean's
/// releases before v1.10 merged a package's modules into.
const PACKAGE_PACK_SUFFIX: &str = ".package.slean";

/// The packs of several modules among a build's outputs: package packs, and the hidden files
/// slean's releases before v1.6 installed from the CDN (`.store.slean`), in old reports.
fn package_packs(outputs: &BTreeMap<String, String>) -> impl Iterator<Item = &String> {
    let written = outputs.iter().filter(|(_, hash)| *hash != DELETED);
    written.map(|(f, _)| f).filter(|f| is_pack(f))
}

fn is_pack(file: &str) -> bool {
    let name = file.rsplit_once('/').map_or(file, |(_, n)| n);
    name.ends_with(PACKAGE_PACK_SUFFIX) || name.starts_with('.') && name.ends_with(".slean")
}

/// The modules of a package's builds, reference against slean.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Default)]
pub struct Modules {
    /// Built on both sides, or failed on both, with the same messages.
    pub same: usize,
    /// Run on both sides with another status or other messages.
    pub different: Vec<String>,
    /// Built (or failed) by the reference, and neither on slean.
    pub not_built: Vec<String>,
    /// Built (or failed) by the reference, and on slean in no log line and no file but a package
    /// pack whose modules are not known: one that could not be read, or a report older than
    /// [`Packs`].
    #[serde(default)]
    pub unknown: Vec<String>,
    /// Those of `same` that slean's log does not say it compiled in this run: restored from Lake's
    /// artifact cache or the CDN, or replayed. They are built, and say nothing of slean's compiler.
    #[serde(default)]
    pub restored: usize,
    /// Built by slean alone, with no messages: its own files of a module the prepared tree
    /// already held (a `.slean` for a dependency's `.olean`). Not a difference.
    pub only_slean: usize,
}

impl Modules {
    /// `same/different/not built`, as the report's table shows them, with the unknown ones.
    pub fn counts(&self) -> String {
        let (d, n) = (self.different.len(), self.not_built.len());
        let mut s = format!("{}/{d}/{n}", self.same);
        for (n, what) in [(self.unknown.len(), "unknown"), (self.restored, "restored")] {
            if n > 0 {
                s.push_str(&format!(" ({n} {what})"));
            }
        }
        s
    }
}

/// The modules the reference built and slean did not, as problems. Those a report older than
/// [`Packs`] cannot tell are no problem ([`Modules::unknown`] has them).
pub fn missing(r: &Side, s: &Side) -> Vec<String> {
    let m = compare(r, s);
    let unread = "are in no file of slean's but a package pack that could not be read";
    [
        (&m.not_built, "were not built on slean", true),
        (&m.unknown, unread, s.packs.is_some()),
    ]
    .into_iter()
    .filter(|(v, _, told)| *told && !v.is_empty())
    .map(|(v, what, _)| {
        let n = v.len();
        format!("{n} module(s) the reference built {what}: {}", v.join(", "))
    })
    .collect()
}

/// What one side's log says of the modules of one name (a workspace's packages may each have a
/// `Main`): how many it built, how many of those it compiled (not replayed), how many it failed,
/// and their messages.
#[derive(Default)]
struct Named {
    built: usize,
    compiled: usize,
    failed: usize,
    results: Vec<String>,
}

/// Lake's own job, whose caption reads like a module's.
const JOB_COMPUTATION: &str = "job computation";

/// The module whose name is printed so, in a log or a report. (A module's name has no number: none would name a file, and old
/// reports wrote `ErdosProblems.103` for `ErdosProblems.«103»`.)
fn module(printed: &str) -> Name {
    let string = |name: Name, part: Part<'_>| name.with(Part::Str(&part.to_string()));
    names::printed(printed).fold(Name::ANONYMOUS, string)
}

/// Each module in a side's log. A module Lake only checked the imports of (`Ran`) was not built.
fn logged(log: &NormalizedLog) -> BTreeMap<Name, Named> {
    let mut l: BTreeMap<Name, Named> = BTreeMap::new();
    for b in &log.blocks {
        // Facets (`M:c.o`) and package targets (`pkg/target`) are not modules.
        let Some((mark, verb, target)) = block_head(b).filter(|(m, _, t)| {
            super::compare::JOB_MARKS.contains(m)
                && !t.contains([':', '/'])
                && *t != JOB_COMPUTATION
        }) else {
            continue;
        };
        let e = l.entry(module(target)).or_default();
        if mark == '✖' {
            e.failed += 1;
        } else if verb != "Ran" {
            e.built += 1;
            e.compiled += usize::from(verb == "Built");
        }
        e.results.extend(lean_result(b));
    }
    l.values_mut().for_each(|e| e.results.sort());
    l
}

/// Module names, and under each the paths of such modules' files without their extension: one per
/// package that has a module of that name.
type Files = BTreeMap<Name, BTreeSet<String>>;

/// The modules a side's files say it built. `known` are the names the logs and packs give, for a
/// package that puts its library outside `lib/lean`; `other` is the other side's modules, if
/// they are known already.
fn written(side: &Side, known: &BTreeSet<Name>, other: Option<&Files>) -> Files {
    let mut m = Files::new();
    // Each pack's modules, and the directories it is linked into.
    let mut packs: BTreeMap<&String, (&Vec<String>, Vec<&str>)> = BTreeMap::new();
    for (f, hash) in side.outputs.iter().filter(|(_, hash)| *hash != DELETED) {
        if is_pack(f) {
            if let Some(names) = side.packs.and_then(|p| p.get(hash)) {
                let dir = f.rsplit_once('/').map_or("", |(d, _)| d);
                let links = &mut packs.entry(hash).or_insert((names, vec![])).1;
                links.push(dir);
            }
            continue;
        }
        let beside = |s: &str| side.outputs.contains_key(&format!("{s}.ilean"));
        let stem = match f.strip_suffix(".trace") {
            // A module Lake took from its artifact cache can leave only its trace and its
            // `.ilean`; the trace of anything else has no `.ilean` beside it.
            Some(s) => beside(s).then_some(s),
            None => f
                .strip_suffix(".olean")
                .or_else(|| f.strip_suffix(".slean")),
        };
        if let Some(s) = stem
            && let Some(name) = module_name(s, known, f.ends_with(".slean") || beside(s))
        {
            m.entry(name).or_default().insert(s.to_string());
        }
    }
    // A pack holds a module once, whatever it is linked into: the module is where the other side
    // has it, if it has, and not where this side has a file of its own for that name.
    for (names, dirs) in packs.values() {
        for n in *names {
            let n = &module(n);
            let parts = modname::stem(n);
            let at = |d: &&str| match *d {
                "" => parts.clone(),
                d => format!("{d}/{parts}"),
            };
            let there = other.and_then(|o| o.get(n));
            let own = m.entry(n.clone()).or_default();
            let free: Vec<String> = dirs.iter().map(at).filter(|s| !own.contains(s)).collect();
            let stem = free
                .iter()
                .find(|s| there.is_some_and(|t| t.contains(*s)))
                .or(free.first());
            own.extend(stem.cloned());
        }
    }
    m
}

/// The name of the module whose files are at `stem`: its path under Lake's `lib/lean`, or, in a
/// package that puts its library elsewhere, the longest end of the path that is a known name; if
/// none is, the whole path for a file that is a module's (`sure`): a `.slean`, or one with its
/// `.ilean` beside it. Any other is not: Lake's compiled `lakefile`, data a package's own code
/// saves as `.olean` files (TorchLean, 3,303 of them).
fn module_name(stem: &str, known: &BTreeSet<Name>, sure: bool) -> Option<Name> {
    if let Some((_, m)) = format!("/{stem}").rsplit_once("/lib/lean/") {
        return modname::of_path(Path::new(m));
    }
    let whole = modname::of_path(Path::new(stem))?;
    let parts: Vec<Part<'_>> = whole.parts().collect();
    (0..parts.len())
        .map(|i| parts[i..].iter().copied().collect())
        .find(|m| known.contains(m))
        .or_else(|| sure.then(|| whole.clone()))
}

/// Takes `min(a, b)` from both and gives it back.
fn take(a: &mut usize, b: &mut usize) -> usize {
    let n = (*a).min(*b);
    *a -= n;
    *b -= n;
    n
}

/// Classes every module either side built or failed.
pub fn compare(r: &Side, s: &Side) -> Modules {
    let (rl, sl) = (logged(r.log), logged(s.log));
    let mut known: BTreeSet<Name> = rl.keys().chain(sl.keys()).cloned().collect();
    for packs in [r.packs, s.packs].into_iter().flatten() {
        known.extend(packs.values().flatten().map(|n| module(n)));
    }
    let rf = written(r, &known, None);
    let sf = written(s, &known, Some(&rf));
    let unread: Vec<&str> = package_packs(s.outputs)
        .filter(|f| s.packs.is_none_or(|p| !p.contains_key(&s.outputs[*f])))
        .map(|f| f.rsplit_once('/').map_or("", |(d, _)| d))
        .collect();
    let names: BTreeSet<&Name> = rl
        .keys()
        .chain(sl.keys())
        .chain(rf.keys())
        .chain(sf.keys())
        .collect();
    let (no_log, no_files) = (Named::default(), BTreeSet::new());
    let mut m = Modules::default();
    for name in names {
        let (a, b) = (
            rl.get(name).unwrap_or(&no_log),
            sl.get(name).unwrap_or(&no_log),
        );
        let (af, bf) = (
            rf.get(name).unwrap_or(&no_files),
            sf.get(name).unwrap_or(&no_files),
        );
        // One module, which failed and left a file all the same, failed.
        let one = af.union(bf).count() <= 1 && a.built + a.failed <= 1 && b.built + b.failed <= 1;
        let files = |l: &Named, f: &BTreeSet<String>| if one && l.failed > 0 { 0 } else { f.len() };
        let (an, bn) = (files(a, af), files(b, bf));
        // Built modules: those whose files both sides wrote, then those a log line names without
        // saying whose they are, against what is left on the other side.
        let mut same = af.intersection(bf).count().min(an).min(bn);
        let (mut a_file, mut b_file) = (an - same, bn - same);
        let (mut a_line, mut b_line) = (a.built.saturating_sub(an), b.built.saturating_sub(bn));
        same += take(&mut a_file, &mut b_line)
            + take(&mut a_line, &mut b_file)
            + take(&mut a_line, &mut b_line);
        let (mut a_built, mut b_built) = (a_file + a_line, b_file + b_line);
        // Of the modules both built, those slean's log does not say it compiled.
        let restored = same.saturating_sub(b.compiled);
        let (mut a_failed, mut b_failed) = (a.failed, b.failed);
        same += take(&mut a_failed, &mut b_failed);
        let mut different =
            take(&mut a_built, &mut b_failed) + take(&mut a_failed, &mut b_built) + b_failed;
        let missing = a_built + a_failed;
        // Other messages, which no module counted above explains.
        if a.results != b.results && different == 0 && missing == 0 {
            let from = if same > 0 { &mut same } else { &mut b_built };
            different = take(from, &mut 1);
        }
        m.same += same;
        m.restored += restored.min(same);
        m.only_slean += b_built;
        m.different
            .extend(std::iter::repeat_n(name.to_string(), different));
        let mut left = af.difference(bf).peekable();
        let in_unread = if left.peek().is_none() {
            !unread.is_empty()
        } else {
            left.any(|stem| unread.iter().any(|d| Path::new(stem).starts_with(d)))
        };
        let list = if in_unread {
            &mut m.unknown
        } else {
            &mut m.not_built
        };
        list.extend(std::iter::repeat_n(name.to_string(), missing));
    }
    m
}

#[cfg(test)]
mod tests {
    use super::super::compare::{self, Verdict, compare_lean_results, normalize_log};
    use super::super::prepare::SideRun;
    use super::super::report::{PackageResult, Report};
    use super::super::{judge, recompare, rejudge, reusable};
    use super::*;
    use slean_oracle::process::{Exit, Usage};

    const LIB: &str = ".lake/build/lib/lean";

    fn files(names: &[&str]) -> BTreeMap<String, String> {
        names
            .iter()
            .map(|n| (n.to_string(), format!("hash of {n}")))
            .collect()
    }

    /// A side's build: its exit code, its log, the files it wrote and what its packs hold.
    fn run(code: i32, log: &str, outputs: &[&str], packs: &[(&str, &[&str])]) -> SideRun {
        SideRun {
            exit: Exit::Code(code),
            usage: Usage {
                wall_s: 1.0,
                user_s: 0.0,
                sys_s: 0.0,
                max_rss_kb: 1,
                major_faults: 0,
                instructions: None,
                cycles: None,
                load1: None,
                others: None,
                pss_anon_kb: None,
            },
            log: normalize_log(log, &[]),
            seconds: Default::default(),
            outputs: files(outputs),
            packs: Some(
                packs
                    .iter()
                    .map(|(f, ms)| {
                        let names = ms.iter().map(|m| m.to_string()).collect();
                        (format!("hash of {f}"), names)
                    })
                    .collect(),
            ),
            noop: None,
            probes: None,
            programs: vec![],
            tree: None,
            work_resolved: None,
            stdout: "o".into(),
            stderr: "e".into(),
            started_unix: 0,
        }
    }

    fn modules(r: &SideRun, s: &SideRun) -> Modules {
        compare(&r.compared(), &s.compared())
    }

    fn lean_results(r: &SideRun, s: &SideRun) -> (Verdict, Vec<String>) {
        compare_lean_results(&r.compared(), &s.compared())
    }

    fn package(verdict: Verdict, r: Vec<SideRun>, s: Vec<SideRun>) -> PackageResult {
        let json = serde_json::json!({
            "name": "a/b",
            "key": "a--b@000000000000~sub--dir",
            "rev": "0".repeat(40),
            "verdict": verdict,
            "reference": r,
            "slean": s,
        });
        serde_json::from_value(json).unwrap()
    }

    fn report(packages: Vec<PackageResult>) -> Report {
        Report {
            tier: "t".into(),
            manifest: "m".into(),
            reference: "r".into(),
            slean: Some("s".into()),
            jobs: 1,
            rounds: 1,
            cpus: None,
            machine: "x".into(),
            started_utc: "u".into(),
            out_of_the_box: true,
            ab_env: vec![],
            packages,
        }
    }

    const STOCK: &str = "✔ [1/3] Built P.A (1s)\n⚠ [2/3] Built P.B (1s)\nwarning: P/B.lean:1:0: unused\n✔ [3/3] Built P.C (1s)\nBuild completed successfully (3 jobs).\n";
    const SKIPS_C: &str = "✔ [1/2] Built P.A (1s)\n⚠ [2/2] Built P.B (1s)\nwarning: P/B.lean:1:0: unused\nBuild completed successfully (2 jobs).\n";

    fn stock() -> SideRun {
        let d = LIB;
        let f = [
            format!("{d}/P/A.olean"),
            format!("{d}/P/B.olean"),
            format!("{d}/P/C.olean"),
        ];
        run(0, STOCK, &[&f[0], &f[1], &f[2]], &[])
    }

    /// Both builds end with exit code 0 and print the same messages; slean never built `P.C`.
    fn skips_c() -> SideRun {
        let f = [format!("{LIB}/P/A.slean"), format!("{LIB}/P/B.slean")];
        run(0, SKIPS_C, &[&f[0], &f[1]], &[])
    }

    /// spec 040 FR94: a module stock Lean built without a message and slean never built is a
    /// difference, though both builds end with exit code 0 and print the same messages.
    #[test]
    fn a_silently_skipped_module_is_not_a_match() {
        let (r, s) = (stock(), skips_c());
        let m = modules(&r, &s);
        assert_eq!(m.counts(), "2/0/1");
        assert_eq!(m.not_built, ["P.C"]);
        assert_eq!(
            lean_results(&r, &s),
            (
                Verdict::LeanDiffers,
                vec!["1 module(s) the reference built were not built on slean: P.C".to_string()]
            )
        );
        // Restored from the artifact cache, it has no job line: its files say it was built, its
        // `.slean` or, when Lake leaves that in the cache, its trace beside its `.ilean`.
        let restored = |run: &SideRun, dir: &str, files: &[&str]| {
            let mut run = run.clone();
            for f in files {
                run.outputs.insert(format!("{dir}/{f}"), "h".into());
            }
            run
        };
        let lib = format!("{LIB}/P");
        for files in [&["C.slean"][..], &["C.trace", "C.ilean"]] {
            let s = restored(&s, &lib, files);
            assert_eq!(modules(&r, &s).counts(), "3/0/0 (1 restored)", "{files:?}");
            assert_eq!(lean_results(&r, &s).0, Verdict::LeanMatch, "{files:?}");
        }
        // A file slean deleted, or another file's trace, does not say so.
        let mut s = restored(&s, &lib, &["C.so.trace", "C.ir.trace"]);
        s = restored(&s, ".lake/build/ir/P", &["C.c.o.trace", "C.trace"]);
        s.outputs.insert(format!("{LIB}/P/C.olean"), DELETED.into());
        assert_eq!(modules(&r, &s).not_built, ["P.C"]);
        let r = restored(&r, &lib, &["C.so.trace", "C.ir.trace"]);
        assert_eq!(modules(&r, &stock()).counts(), "3/0/0");
        // Nor is one the reference restored from its cache missed, wherever its library is.
        let files = ["C.trace", "C.ilean"];
        let r = restored(&skips_c(), &lib, &files);
        assert_eq!(modules(&r, &skips_c()).not_built, ["P.C"]);
        let r = restored(&skips_c(), "dep/oleans", &files);
        assert_eq!(modules(&r, &skips_c()).not_built, ["dep.oleans.C"]);
        assert_eq!(modules(&r, &r).counts(), "3/0/0 (1 restored)");
        // slean leaves its `.slean` there, without an `.ilean`.
        let s = restored(&skips_c(), "dep/oleans", &["C.slean", "C.trace"]);
        assert_eq!(modules(&r, &s).counts(), "3/0/0 (1 restored)");
        assert_eq!(lean_results(&r, &s).0, Verdict::LeanMatch);
    }

    /// An empty module's pack, as `lean` writes one.
    fn module_pack(key: &str, tag: u8) -> Vec<u8> {
        use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
        struct Empty;
        impl ObjGraph for Empty {
            type Id = usize;
            fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
                Ok(match id {
                    0 => Node::Ctor {
                        tag: 0,
                        fields: vec![Child::Obj(1); 5],
                        scalars: &[0; 8],
                    },
                    _ => Node::Array(vec![]),
                })
            }
        }
        let version = format!("4.0.{}", tag);
        let bytes = Compactor::new(0x1000_0000)
            .write_part(
                &Empty,
                Child::Obj(0),
                &version,
                slean_base::lean_release::GITHASH,
                slean_olean::header::FLAG_GMP,
                4,
            )
            .unwrap();
        let part = slean_olean::image::Part::from_vec(format!("{key}.olean").into(), bytes.clone());
        let image = slean_olean::image::Image::from_parts(vec![part.unwrap()]).unwrap();
        let hashes =
            slean_pack::records::part_hashes_record(&[(slean_base::part::Part::Olean, bytes)]);
        let hashes = slean_pack::adapter::part_hashes_section(hashes);
        slean_pack::adapter::module_pack(&module(key), &image, None, vec![hashes]).unwrap()
    }

    /// spec 040 FR94: a module without a job line is known by its own pack, or by the package's pack that
    /// holds it; one that neither has was not built.
    #[test]
    fn modules_of_a_package_pack_are_built() {
        let root = std::env::temp_dir().join(format!("slean-corpus-packs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let lib = root.join(LIB);
        std::fs::create_dir_all(lib.join("P")).unwrap();
        let base = compare::listing(&root).unwrap();
        let (mut r_log, mut s_log) = (String::new(), String::new());
        let mut r = run(0, "", &[], &[]);
        for i in 0..71u8 {
            r.outputs
                .insert(format!("{LIB}/P/M{i}.olean"), "h".to_string());
            r_log.push_str(&format!("✔ [1/9] Built P.M{i} (1s)\n"));
            if i < 10 {
                s_log.push_str(&format!("✔ [1/9] Built P.M{i} (1s)\n"));
            }
            // slean skips the last module.
            if i < 70 {
                std::fs::write(
                    lib.join(format!("P/M{i}.slean")),
                    module_pack(&format!("P.M{i}"), i),
                )
                .unwrap();
            }
        }
        r.log = normalize_log(&r_log, &[]);
        let mut s = run(0, &s_log, &[], &[]);
        // As `lean` writes them, a pack a module; then as the CDN has them.
        for merged in [false, true] {
            if merged {
                crate::pack_package::gather(&root.join(".lake/build"), "p").unwrap();
            }
            s.outputs = compare::outputs(&base, &root, &[]).unwrap();
            let packs: Vec<&String> = package_packs(&s.outputs).collect();
            let own = s.outputs.keys().any(|f| f.ends_with("/M0.slean"));
            assert_eq!((packs.len(), own), (usize::from(merged), !merged));
            s.packs = Some(read_packs(&root, &s.outputs));
            let m = modules(&r, &s);
            assert_eq!(m.counts(), "70/0/1 (60 restored)", "merged: {merged}");
            assert_eq!((m.not_built, m.only_slean), (vec!["P.M70".to_string()], 0));
        }

        // An unreadable pack: its modules are unknown, and no match.
        std::fs::write(lib.join("cdn.package.slean"), b"not a pack").unwrap();
        s.packs = Some(read_packs(&root, &s.outputs));
        assert_eq!(modules(&r, &s).counts(), "10/0/0 (61 unknown)");
        let (v, p) = lean_results(&r, &s);
        assert_eq!(v, Verdict::LeanDiffers);
        assert!(p[0].contains("could not be read: P.M10, "), "{p:?}");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 040 FR94: a dependency installed from the CDN has one pack and no job lines, and two
    /// packages' modules of one name are told apart by the packs that hold them.
    #[test]
    fn package_packs_name_their_modules() {
        let dep = format!(".lake/packages/dep/{LIB}");
        let log = "✔ [1/3] Built Dep.A (1s)\n✔ [2/3] Built Main (1s)\n✔ [3/3] Built Main (1s)\nBuild completed successfully (4 jobs).\n";
        let (a, m1, m2) = (
            format!("{dep}/Dep/A.olean"),
            format!("{dep}/Main.olean"),
            format!("{LIB}/Main.olean"),
        );
        let r = run(0, log, &[&a, &m1, &m2], &[]);
        let ok = "✔ [1/1] Built Main (1s)\nBuild completed successfully (4 jobs).\n";
        let (cdn, own) = (
            format!("{dep}/cdn.package.slean"),
            format!("{LIB}/p.package.slean"),
        );
        let s = |dep: &[&str], p: &[&str]| run(0, ok, &[&cdn, &own], &[(&cdn, dep), (&own, p)]);
        let whole = s(&["Dep.A", "Main"], &["Main"]);
        let m = modules(&r, &whole);
        assert_eq!(
            (m.counts().as_str(), m.only_slean),
            ("3/0/0 (2 restored)", 0)
        );
        assert_eq!(lean_results(&r, &whole), (Verdict::LeanMatch, vec![]));
        assert_eq!(modules(&r, &s(&["Dep.A"], &["Main"])).not_built, ["Main"]);
        assert_eq!(modules(&r, &s(&["Main"], &["Main"])).not_built, ["Dep.A"]);
        // An older slean's hidden store, whose modules no report lists, is no module either.
        let mut s = run(0, ok, &[&format!("{dep}/.store.slean"), &own], &[]);
        s.packs = None;
        let m = modules(&r, &s);
        assert_eq!(m.counts(), "1/0/0 (2 unknown)");
        assert_eq!(m.unknown, ["Dep.A", "Main"]);
        assert_eq!(m.only_slean, 0);
        // It says nothing of the modules of a package it is not in.
        let s = run(0, ok, &[&own], &[]);
        assert_eq!(modules(&r, &s).not_built, ["Dep.A"]);
        assert_eq!(modules(&r, &s).unknown, ["Main"]);
    }

    /// spec 040 FR94: the CDN's one pack, linked into each package it serves, holds each of its
    /// modules once, where the reference has it.
    #[test]
    fn a_linked_pack_counts_once() {
        let lib = |p: &str| format!(".lake/packages/{p}/{LIB}");
        let links = ["a", "b", "c"].map(|p| format!("{}/cdn.package.slean", lib(p)));
        let slean = |modules: &[&str]| {
            let mut s = run(0, "", &[], &[(&links[0], modules)]);
            let hash = format!("hash of {}", links[0]);
            s.outputs = links.iter().map(|f| (f.clone(), hash.clone())).collect();
            s
        };
        let (x, y) = (
            format!("{}/X.olean", lib("b")),
            format!("{}/Y.olean", lib("c")),
        );
        let r = run(0, "✔ [1/2] Built X\n✔ [2/2] Built Y\n", &[&x, &y], &[]);
        let m = modules(&r, &slean(&["X", "Y", "Z"]));
        assert_eq!(m.counts(), "2/0/0 (2 restored)");
        assert_eq!(m.only_slean, 1, "Z, once");
        // One `Main` in it is not two packages'.
        let (x, y) = (
            format!("{}/Main.olean", lib("a")),
            format!("{}/Main.olean", lib("b")),
        );
        let r = run(
            0,
            "✔ [1/2] Built Main\n✔ [2/2] Built Main\n",
            &[&x, &y],
            &[],
        );
        assert_eq!(modules(&r, &slean(&["Main"])).not_built, ["Main"]);
        // Beside a `Main` slean built itself, it is the other package's.
        let mut s = slean(&["Main"]);
        let own = x.replace(".olean", ".slean");
        s.outputs.insert(own, "h".into());
        assert_eq!(modules(&r, &s).counts(), "2/0/0 (2 restored)");
    }

    /// spec 040 FR94: a module only one side's log names, and one the prepared tree held that the
    /// reference replays and slean writes anew.
    #[test]
    fn a_module_one_side_only_logs_is_matched_with_the_other_s_files() {
        let r = run(0, "✔ [1/1] Replayed Dep.A\n", &[], &[]);
        let s = run(0, "", &["dep/lib/lean/Dep/A.slean"], &[]);
        assert_eq!(modules(&r, &s).counts(), "1/0/0 (1 restored)");
        assert_eq!(modules(&s, &r).counts(), "1/0/0 (1 restored)");
        // Built by slean alone: with messages it is a difference, without it is not.
        let none = run(0, "", &[], &[]);
        assert_eq!(modules(&none, &s).only_slean, 1);
        let warns = run(0, "⚠ [1/1] Built Dep.A\nwarning: w\n", &[], &[]);
        assert_eq!(modules(&none, &warns).different, ["Dep.A"]);
        assert_eq!(modules(&none, &warns).only_slean, 0);
    }

    /// spec 040 FR94: files named `.olean` that are no module's, such as data a package's own code
    /// saves, are not taken for modules slean skipped.
    #[test]
    fn data_files_are_no_modules() {
        let log = "✔ [1/1] Built P.A (1s)\nBuild completed successfully (2 jobs).\n";
        let a = format!("{LIB}/P/A.olean");
        let data = [
            ".lake/build/routes/P.A.Cover/10269831151665705741.olean",
            ".lake/config/p/lakefile.olean",
        ];
        let r = run(0, log, &[&a, data[0], data[1]], &[]);
        let s = run(0, log, &[&a.replace(".olean", ".slean")], &[]);
        let m = modules(&r, &s);
        assert_eq!((m.counts().as_str(), m.only_slean), ("1/0/0", 0));
    }

    /// spec 040 FR94: a skipped module is a plain difference, not explained by a module that
    /// differs in metavariable numbers or that hit a heartbeat timeout: nothing says it was
    /// behind it.
    #[test]
    fn a_skipped_module_is_not_explained_away() {
        let ok = "Build completed successfully (2 jobs).\n";
        let r = run(
            0,
            &format!("ℹ [1/2] Built A\ninfo: A.lean:1:0: ?m.93\n✔ [2/2] Built B\n{ok}"),
            &[],
            &[],
        );
        let s = run(
            0,
            &format!("ℹ [1/1] Built A\ninfo: A.lean:1:0: ?m.99\n{ok}"),
            &[],
            &[],
        );
        assert_eq!(lean_results(&r, &s).0, Verdict::LeanDiffers);
        let timeout = "✖ [1/1] Building A\nerror: A.lean:1:0: (kernel) deterministic timeout\n";
        let end = "Some required targets logged failures:\n- A\nerror: build failed\n";
        let s = run(1, &format!("{timeout}{end}"), &[], &[]);
        let (v, p) = lean_results(&r, &s);
        assert_eq!(v, Verdict::LeanDiffers);
        assert!(p.iter().any(|l| l.ends_with("not built on slean: B")));
        let s = run(1, &format!("{timeout}✔ [2/2] Built B\n{end}"), &[], &[]);
        assert_eq!(lean_results(&r, &s).0, Verdict::HeartbeatTimeouts);
    }

    /// spec 040 FR94: each module is in one class: failed alike or not, messages alike or not,
    /// only import-checked, built by slean alone, or of the same name in two packages.
    #[test]
    fn every_module_is_in_one_class() {
        let r = run(
            1,
            "✔ [1/9] Built A\n✖ [2/9] Building B\nerror: B.lean:1:0: x\n✔ [3/9] Built C\n⚠ [4/9] Built D\nwarning: D.lean:1:0: old\n⚠ [5/9] Built E\nwarning: E.lean:1:0: w\n✔ [6/9] Built Main\n✔ [7/9] Built A:c.o\n⚠ [8/9] Ran job computation\nwarning: w\nerror: build failed\n",
            &["lib/lean/Main.olean", "dep/lib/lean/Main.olean"],
            &[],
        );
        let s = run(
            1,
            "✔ [1/9] Built A\n✖ [2/9] Building B\nerror: B.lean:1:0: x\n✖ [3/9] Building C\nerror: C.lean:1:0: (kernel) deterministic timeout\n✔ [4/9] Built D\n⚠ [5/9] Ran E\nwarning: E.lean: bad import\n✔ [6/9] Built Main\nerror: build failed\n",
            &["lib/lean/Main.slean", "dep/lib/lean/Mathlib/X.slean"],
            &[],
        );
        let m = modules(&r, &s);
        assert_eq!(m.same, 3, "A, B (failed alike) and one Main: {m:?}");
        assert_eq!(m.different, ["C", "D"]);
        assert_eq!(m.not_built, ["E", "Main"], "E only import-checked");
        assert_eq!(m.only_slean, 1);
        // A module that failed on both sides does not stand for another package's of its name.
        let failed = "✖ [1/3] Building Main\nerror: Main.lean:1:0: x\n";
        let end = "Some required targets logged failures:\n- Main\nerror: build failed\n";
        let r = run(
            1,
            &format!("{failed}✔ [2/3] Built Main (1s)\n{end}"),
            &["dep/lib/lean/Main.olean"],
            &[],
        );
        let s = run(1, &format!("{failed}{end}"), &[], &[]);
        assert_eq!(modules(&r, &s).counts(), "1/0/1");
        assert_eq!(lean_results(&r, &s).0, Verdict::LeanDiffers);
        // Restored on slean without a job line, it is there.
        let mut s = s;
        s.outputs = files(&["dep/lib/lean/Main.slean"]);
        assert_eq!(modules(&r, &s).counts(), "2/0/0 (1 restored)");
        assert_eq!(lean_results(&r, &s).0, Verdict::SameFailure);
        // Failed on one side only, whatever file it left.
        let ok = run(0, "✔ [1/1] Built Main\n", &["lib/lean/Main.olean"], &[]);
        let bad = run(1, &format!("{failed}{end}"), &["lib/lean/Main.slean"], &[]);
        for (r, s) in [(&ok, &bad), (&bad, &ok)] {
            assert_eq!(modules(r, s).counts(), "0/1/0");
        }
    }

    /// spec 040 FR94: a module is counted once, by its files and its log line together, when its
    /// package's library directory is not Lake's default and when its name is written with
    /// guillemets.
    #[test]
    fn a_module_s_files_and_log_line_are_one_module() {
        let log = "✔ [1/4] Built Foo.Bar\n✔ [2/4] Built «a-b»\n✔ [3/4] Built Notes.«Chapter 1» (1s)\n✔ [4/4] Built Arxiv.«2607.2»\n";
        let r = run(
            0,
            log,
            &[
                "out/oleans/Foo/Bar.olean",
                "out/oleans/a-b.olean",
                "lib/lean/Notes/Chapter 1.olean",
                "lib/lean/Arxiv/2607.2.olean",
            ],
            &[],
        );
        let pack = "out/oleans/p.package.slean";
        let s = run(0, log, &[pack], &[(pack, &["Foo.Bar", "a-b"])]);
        let m = modules(&r, &s);
        assert_eq!((m.counts().as_str(), m.only_slean), ("4/0/0", 0));
    }

    /// spec 040 FR94: every difference is listed, however many there are, and the lines two
    /// blocks of one module do not share however long the blocks are.
    #[test]
    fn every_difference_is_listed() {
        let log = |word: &str| -> String {
            (0..40)
                .map(|i| {
                    let same = "warning: x\n".repeat(25);
                    format!("⚠ [1/9] Built M{i}\n{same}warning: M{i}.lean:1:0: {word}\n")
                })
                .collect()
        };
        let (r, s) = (run(0, &log("old"), &[], &[]), run(0, &log("new"), &[], &[]));
        let (_, lean) = lean_results(&r, &s);
        let (_, bytes) = compare::compare(&r.compared(), &s.compared(), 8);
        for i in 0..40 {
            for (who, word) in [("the reference", "old"), ("slean", "new")] {
                let shown = format!(
                    "M{i} ⏎ warning: M{i}.lean:1:0: {word} ⏎ (and 25 line(s) both sides print)"
                );
                let l = format!("only {who}'s Lean reported: ⚠ {shown}");
                assert!(lean.contains(&l), "missing: {l}\n{lean:?}");
                let l = format!("only {who} printed: ⚠ Built {shown}");
                assert!(bytes.contains(&l), "missing: {l}");
            }
        }
        assert_eq!((lean.len(), bytes.len()), (80, 80));
        // Two packages' `Main`: their blocks are shown whole, not one against the other.
        let two = |a: &str| {
            run(
                0,
                &format!("ℹ Built Main\ninfo: {a}\nℹ Built Main\ninfo: b\ninfo: {a}\n"),
                &[],
                &[],
            )
        };
        let p = lean_results(&two("x"), &two("y")).1;
        assert_eq!(p.len(), 4);
        assert!(p.contains(&"only slean's Lean reported: ℹ Main ⏎ info: b ⏎ info: y".to_string()));
        // Lines in another order, and a line one side lacks.
        let r = run(0, "ℹ [1/1] Built A\ninfo: a\ninfo: b\n", &[], &[]);
        let swapped = run(0, "ℹ [1/1] Built A\ninfo: b\ninfo: a\n", &[], &[]);
        assert_eq!(
            lean_results(&r, &swapped).1,
            [
                "only the reference's Lean reported: ℹ A ⏎ info: a ⏎ info: b",
                "only slean's Lean reported: ℹ A ⏎ info: b ⏎ info: a"
            ]
        );
        let less = run(0, "ℹ [1/1] Built A\ninfo: a\n", &[], &[]);
        assert_eq!(
            lean_results(&r, &less).1,
            [
                "only the reference's Lean reported: ℹ A ⏎ info: b ⏎ (and 1 line(s) both sides print)",
                "only slean's Lean reported: ℹ A ⏎ (and 1 line(s) both sides print)"
            ]
        );
    }

    /// spec 040 FR94: a module a later round skips is a difference too: later rounds find slean's
    /// caches warm, and the fastest round gives the speedup.
    #[test]
    fn a_later_round_that_skips_a_module_differs() {
        let mut whole = stock();
        whole.outputs = files(&[
            &format!("{LIB}/P/A.slean"),
            &format!("{LIB}/P/B.slean"),
            &format!("{LIB}/P/C.slean"),
        ]);
        let r = [stock(), stock()];
        assert_eq!(
            judge(&r, &[whole.clone(), whole.clone()], true).0,
            Verdict::LeanMatch
        );
        let (v, p, _) = judge(&r, &[whole, skips_c()], true);
        assert_eq!(v, Verdict::LeanDiffers);
        assert_eq!(
            p,
            ["slean's round 2: 1 module(s) the reference built were not built on slean: P.C"]
        );
    }

    /// spec 040 FR94: `--resume` gives a result recorded before modules were counted the verdict
    /// its recorded runs give now, builds again what it cannot tell or what was not prepared,
    /// and leaves a byte comparison's verdict; the report shows the counts, the module, and which
    /// of a repository's packages it is.
    #[test]
    fn earlier_results_are_judged_again() {
        let old = |p: PackageResult| reusable(report(vec![p]), Some("s"), false);
        let was = package(Verdict::LeanMatch, vec![stock()], vec![skips_c()]);
        let new = old(was.clone());
        assert_eq!(new[0].verdict, Verdict::LeanDiffers);
        let md = report(new).markdown();
        assert!(md.contains("| a/b (sub/dir) |  | lean-results-differ | 0 | 0 |"));
        assert!(md.contains("| 2/0/1 |"), "{md}");
        assert!(md.contains("- 1 module(s) the reference built were not built on slean: P.C\n"));

        // The second round could not be built: built again, not judged on the first, and
        // `--recompare` keeps its reason.
        let mut unprepared = package(Verdict::NotPrepared, vec![stock()], vec![stock()]);
        unprepared.problems = vec!["slean build: No space left on device".into()];
        assert!(old(unprepared.clone()).is_empty());
        let mut again = report(vec![unprepared, was.clone()]);
        recompare(&mut again);
        assert_eq!(again.packages[0].verdict, Verdict::NotPrepared);
        assert_eq!(again.packages[0].problems.len(), 1);
        assert_eq!(again.packages[1].verdict, Verdict::LeanDiffers);
        // A package whose builds were all made, which starts as not prepared, is judged.
        let mut built = package(Verdict::NotPrepared, vec![stock()], vec![stock()]);
        rejudge(&mut built, true);
        assert_eq!(built.verdict, Verdict::LeanMatch);
        assert_eq!(built.modules.unwrap().counts(), "3/0/0");

        // slean's modules are in a pack the report does not list: unknown, with a note, and built
        // again.
        let mut packed = package(Verdict::LeanMatch, vec![stock()], vec![skips_c()]);
        packed.slean[0].outputs = files(&[&format!("{LIB}/p.package.slean")]);
        packed.slean[0].packs = None;
        rejudge(&mut packed, true);
        assert_eq!(packed.verdict, Verdict::LeanMatch);
        assert_eq!(packed.modules.as_ref().unwrap().unknown, ["P.C"]);
        assert_eq!(packed.notes.len(), 1, "{:?}", packed.notes);
        rejudge(&mut packed, true);
        assert_eq!(packed.notes.len(), 1, "judged twice: {:?}", packed.notes);
        packed.modules = None;
        assert!(old(packed.clone()).is_empty());
        // So too when only a later round, or the A/B build, has such a pack.
        let warm = packed.slean[0].clone();
        let mut later = package(
            Verdict::LeanMatch,
            vec![stock()],
            vec![stock(), warm.clone()],
        );
        let mut ab = package(Verdict::LeanMatch, vec![stock()], vec![stock()]);
        ab.slean_ab = vec![warm];
        for p in [&mut later, &mut ab] {
            assert!(old(p.clone()).is_empty());
            rejudge(p, true);
            assert_eq!((p.verdict, p.notes.len()), (Verdict::LeanMatch, 1));
        }

        let mut bytes = report(vec![package(
            Verdict::Identical,
            vec![stock()],
            vec![skips_c()],
        )]);
        bytes.out_of_the_box = false;
        let kept = reusable(bytes, Some("s"), false);
        assert_eq!(kept[0].verdict, Verdict::Identical);
        assert_eq!(kept[0].modules.as_ref().unwrap().counts(), "2/0/1");

        // Another slean's results are reused only on request, and only those that agree.
        assert!(reusable(report(vec![was.clone()]), Some("t"), false).is_empty());
        assert!(reusable(report(vec![was]), Some("t"), true).is_empty());
        let same = package(Verdict::LeanMatch, vec![stock()], vec![stock()]);
        let kept = reusable(report(vec![same]), Some("t"), true);
        assert_eq!(kept[0].verdict, Verdict::LeanMatch);
        assert_eq!(kept[0].notes.len(), 1);
    }

    /// spec 040 FR94 (FR83): the A/B experiment's build is held to the same rule, once however
    /// often it is judged.
    #[test]
    fn an_ab_build_that_skips_a_module_differs() {
        let mut p = package(Verdict::LeanMatch, vec![stock()], vec![stock()]);
        p.slean_ab = vec![skips_c()];
        for _ in 0..2 {
            rejudge(&mut p, true);
            assert_eq!(p.verdict, Verdict::LeanMatch);
            assert_eq!(p.ab_verdict, Some(Verdict::LeanDiffers));
            assert_eq!(
                p.problems,
                ["A/B build: 1 module(s) the reference built were not built on slean: P.C"]
            );
        }
    }
}
