//! `cargo xtask elab-smoke` (spec 004 DEC-12): a fifteen-second check of the elaborator before a
//! push of elaborator or meta-arena changes. Seven stdlib modules and Lake's command line
//! elaborated from their sources (binder inference, `isDefEq`, `elabApp`; stdlib `simp`;
//! `Init.Classical`, the array lemmas) and seven of Lean's tests (native `isDefEq` write-back,
//! `binop%`, `Bool` simp lemmas, `conv` arguments, a type class loop that must end), in parallel,
//! each within 15 seconds, with the toolchain the workspace built; and how often the stdlib modules
//! ask the native engine, by kind of question ([`QUESTIONS`]). `cargo xtask pre-push` runs it when the
//! commits it checks touch those crates' sources and a toolchain built from them is there.

use slean_oracle::process::{Exit, Spec, run};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str = "  elab-smoke [--lean BIN]
      spec 004 DEC-12: the elaborator's fifteen-second smoke check, with BIN (default
      target/slean-toolchain/bin/lean): stdlib's Std/Data/Internal/List/Associative.lean,
      Init/Data/Slice/InternalLemmas.lean, Init/Classical.lean, Init/Data/Array/Lemmas.lean,
      Init/Data/List/Basic.lean, Init/Grind/Ring/CommSolver.lean and Std/Http/Internal/Char.lean
      elaborated from their sources (`--root=stdlib/src`), Lake/CLI/Main.lean from Lake's,
      and Lean's tests/elab grind_11545, grind_t1, hmul2, newfrontend5, bool_simp and conv_arg
      (from target/lean4, linked to the oracle's checkout where it isn't there) succeed, and
      tests/elab_fail/tcloop ends, each within 15 s, all at once; a file that isn't there fails.
      The modules' questions to the native engine, by kind, are at most a quarter more than its
      table says (spec 027 FR42).
      pre-push runs it when the commits touch ports/slean-meta-arena or slean-lean's elab,
      elab_decl, meta, simp, tactic, tactic_meta or grind sources and the toolchain was built
      from the tree, and while it has the time; `main` is asked it all the time.
";

/// Each check's limit, by the clock, where nothing else runs beside them.
const LIMIT: Duration = Duration::from_secs(15);

/// Where the other checks of a push do ([`pre_push`]): one that never ends is ended all the same, and one that takes 12 s alone isn't called wrong for their work. (Dec 30, 2026: so it was,
/// at 15.) `main` asks the other limit, on a machine of its own.
const LIMIT_BESIDE_OTHERS: Duration = Duration::from_secs(60);

/// spec 027 FR42: how many questions of each kind the modules from `stdlib/src` ask the native
/// engine, all together (`SLEAN_DEBUG=defeq-native-stats`), measured on this branch
/// (Lean 4.33.1). Its `isArrowProposition'` has no quick case for an applied bound variable
/// (`motive t`), which a later Lean added, so `getLevel` and `isProof` are asked oftener
/// here than on `main`: that is this version's own code, not a quick case lost in the merge. Meta answers many of them from a term's head
/// alone, before the engine, as Lean's own quick cases do. Without one, every answer stays
/// right and only the time shows it: `unfoldDefinition?` asks 87,491 questions here without its
/// quick case, and `exact?` over all of Mathlib takes nearly twice as long.
const QUESTIONS: [(&str, u64); 13] = [
    ("isDefEq(mvars)", 123_645),
    ("whnf", 46_429),
    ("synthInstance?", 29_387),
    ("mkAppM and the like", 28_947),
    ("isDefEq", 26_643),
    ("unfoldDefinition?", 5_132),
    ("getFunInfo", 1_743),
    ("reduceRecMatcher?", 1_504),
    ("checkedAssign", 756),
    ("whnfCore", 348),
    ("abstractMVars", 323),
    ("reduceMatcher?", 20),
    ("reduceProj?", 1),
];

/// The questions of one run, from what `defeq-native-stats` writes: `<kind>-native: answered <n>,
/// stuck <n>, …`, again as the counts grow, the last line of a kind its total.
fn questions(log: &str) -> BTreeMap<String, u64> {
    let mut asked = BTreeMap::new();
    for line in log.lines() {
        let Some((kind, rest)) = line.split_once("-native: answered ") else {
            continue;
        };
        let mut counts = rest.split(", ").take(2).map(|n| {
            let digits = n.strip_prefix("stuck ").unwrap_or(n);
            digits.parse::<u64>().unwrap_or(0)
        });
        let n = counts.next().unwrap_or(0) + counts.next().unwrap_or(0);
        let most = asked.entry(kind.to_string()).or_insert(0);
        *most = n.max(*most);
    }
    asked
}

/// The kinds of `asked` that are more than a quarter over [`QUESTIONS`] (and more than a thousand
/// questions over it, for the rare kinds and for a new one).
fn asked_too_often(asked: &BTreeMap<String, u64>) -> Vec<String> {
    let known = |kind: &str| QUESTIONS.iter().find(|q| q.0 == kind).map_or(0, |q| q.1);
    asked
        .iter()
        .map(|(kind, &n)| (kind, n, known(kind)))
        .filter(|&(_, n, known)| n > known + known / 4 && n > known + 1_000)
        .map(|(kind, n, known)| format!("`{kind}` {n} times, where the table says {known}"))
        .collect()
}

/// The sources whose changes the check guards: ports/slean-meta-arena, and these directories of
/// slean-lean's sources.
const ELAB_DIRS: [&str; 10] = [
    "elab",
    "elab_decl",
    "meta",
    "meta_match",
    "simp",
    "sym",
    "tactic",
    "tactic_do",
    "tactic_meta",
    "grind",
];

/// Whether any of the changed `files` (paths from the repository's root) is the check's.
pub fn touches_elab(files: &[&str]) -> bool {
    files.iter().any(|f| {
        f.starts_with("ports/slean-meta-arena/")
            || f.strip_prefix("ports/slean-lean/src/").is_some_and(|rest| {
                rest.split_once('/')
                    .is_some_and(|(dir, _)| ELAB_DIRS.contains(&dir))
            })
    })
}

/// One check: what it runs, where, and whether it must succeed (else it must only end).
struct Check {
    name: String,
    cwd: PathBuf,
    args: Vec<String>,
    must_succeed: bool,
    /// Its questions to the native engine count ([`QUESTIONS`]).
    counted: bool,
}

impl Check {
    /// The file it elaborates, the last argument.
    fn file(&self) -> PathBuf {
        self.cwd.join(self.args.last().expect("a file"))
    }
}

/// The checks, all of them: one whose file isn't there is an error that names it (spec 004 FR71).
fn checks(root: &Path, scratch: &Path) -> Result<Vec<Check>, String> {
    let all = every_check(root, scratch);
    let gone: Vec<&str> = all
        .iter()
        .filter(|c| !c.file().is_file())
        .map(|c| c.name.as_str())
        .collect();
    match gone.is_empty() {
        true => Ok(all),
        false => Err(format!(
            "elab-smoke (spec 004 DEC-12): {} of {} checks have no file: {}",
            gone.len(),
            all.len(),
            gone.join(", ")
        )),
    }
}

/// The checks under `root`; the stdlib ones run in `scratch` (where a timed-out run's stacks are
/// written, never the checkout).
fn every_check(root: &Path, scratch: &Path) -> Vec<Check> {
    let mut out = Vec::new();
    let src = root.join("stdlib/src");
    for m in [
        "Std/Data/Internal/List/Associative.lean",
        "Init/Data/Slice/InternalLemmas.lean",
        "Init/Classical.lean",
        "Init/Data/Array/Lemmas.lean",
        // Dec 19: three breaks that reached main (the list API, grind's ring solver, `maxRecDepth`
        // on a deep match), each a few seconds.
        "Init/Data/List/Basic.lean",
        "Init/Grind/Ring/CommSolver.lean",
        "Std/Http/Internal/Char.lean",
    ] {
        out.push(Check {
            name: format!("stdlib/src/{m}"),
            cwd: scratch.to_path_buf(),
            args: vec![
                format!("--root={}", src.display()),
                src.join(m).display().to_string(),
            ],
            must_succeed: true,
            counted: true,
        });
    }
    // Lake's command line (Lake/CLI/Main.lean, with Lake's own root): the elaborator on Lake's
    // largest module.
    let lake = root.join("stdlib/src/lake");
    out.push(Check {
        name: "stdlib/src/lake/Lake/CLI/Main.lean".into(),
        cwd: scratch.to_path_buf(),
        args: vec![
            format!("--root={}", lake.display()),
            lake.join("Lake/CLI/Main.lean").display().to_string(),
        ],
        must_succeed: true,
        counted: true,
    });
    // Lean's tests as tests/elab's run_test.sh runs them (tests/elab_fail's without the
    // compiler option), from their directory.
    let tests = root.join("target/lean4/tests");
    let lean_args = |dir: &str| -> Vec<String> {
        let mut a: Vec<String> = [
            "--root=..",
            "-DprintMessageEndPos=true",
            "-Dlinter.all=false",
            "-DElab.inServer=true",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        if dir == "elab" {
            a.push("-Dcompiler.postponeCompile=false".into());
        }
        a
    };
    for (dir, file, must_succeed) in [
        ("elab", "grind_11545.lean", true),
        ("elab", "grind_t1.lean", true),
        ("elab", "hmul2.lean", true),
        ("elab", "newfrontend5.lean", true),
        ("elab", "bool_simp.lean", true),
        ("elab", "conv_arg.lean", true),
        ("elab_fail", "tcloop.lean", false),
    ] {
        let mut args = lean_args(dir);
        args.push(file.into());
        out.push(Check {
            name: format!("tests/{dir}/{file}"),
            cwd: tests.join(dir),
            args,
            must_succeed,
            counted: false,
        });
    }
    out
}

/// Runs the checks with `lean`, all at once; `Err` lists those that failed or did not end within `limit`.
fn smoke(root: &Path, lean: &Path, limit: Duration) -> Result<(), String> {
    let logs = root.join("target/elab-smoke");
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    crate::tcb::lean_sources(root)?;
    let checks = checks(root, &logs)?;
    let results: Vec<(String, Result<String, String>)> = slean_base::sync::scope(|s| {
        let handles: Vec<_> = checks
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let log = logs.join(format!("{i}.log"));
                s.spawn(move || {
                    let mut spec = Spec::new(lean, &c.cwd).args(&c.args).timeout(limit);
                    if c.counted {
                        spec = spec.env("SLEAN_DEBUG", "defeq-native-stats");
                    }
                    let r = run(&spec, &log).and_then(|o| {
                        let wall = format!("{:.1} s", o.usage.wall_s);
                        match o.exit {
                            Exit::Code(0) => Ok(wall),
                            Exit::Code(_) | Exit::Signal(_) if !c.must_succeed => Ok(wall),
                            Exit::Timeout => {
                                // spec 040 FR62: the stacks the run's timeout took, kept with its
                                // log (out of the directory it ran in).
                                let stacks = c.cwd.join(slean_oracle::process::TIMEOUT_STACKS_FILE);
                                let kept = log.with_extension("stacks");
                                let top = std::fs::rename(&stacks, &kept)
                                    .ok()
                                    .map(|_| slean_oracle::process::tail(&kept, 12))
                                    .unwrap_or_default();
                                Err(format!(
                                    "did not end in {} s (log {}){}{top}",
                                    limit.as_secs(),
                                    log.display(),
                                    if top.is_empty() {
                                        ""
                                    } else {
                                        ", its stacks:\n"
                                    }
                                ))
                            }
                            e => Err(format!(
                                "{e} in {wall}, log {}:\n{}",
                                log.display(),
                                slean_oracle::process::tail(&log, 15)
                            )),
                        }
                    });
                    (c.name.clone(), r)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| {
                h.join()
                    .unwrap_or_else(|_| ("?".into(), Err("the check panicked".into())))
            })
            .collect()
    });
    let mut failed = Vec::new();
    for (name, r) in &results {
        match r {
            Ok(wall) => eprintln!("elab-smoke: ok {wall:>7}  {name}"),
            Err(e) => {
                eprintln!("elab-smoke: FAILED  {name}: {e}");
                failed.push(name.clone());
            }
        }
    }
    if !failed.is_empty() {
        return Err(format!(
            "elab-smoke (spec 004 DEC-12): {} of {} checks failed: {}",
            failed.len(),
            results.len(),
            failed.join(", ")
        ));
    }
    let mut asked = BTreeMap::new();
    for (i, _) in checks.iter().enumerate().filter(|(_, c)| c.counted) {
        let log = logs.join(format!("{i}.log"));
        let text = std::fs::read(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        for (kind, n) in questions(&String::from_utf8_lossy(&text)) {
            *asked.entry(kind).or_insert(0) += n;
        }
    }
    let often = asked_too_often(&asked);
    if !often.is_empty() {
        return Err(format!(
            "elab-smoke (spec 027 FR42): stdlib's modules ask the native engine {}. If a quick case \
             that Lean answers first is gone (ports/slean-lean/src/meta/whnf.rs, infer_type.rs), \
             put it back; if the questions are meant, change QUESTIONS in xtask/src/elab_smoke.rs.",
            often.join("; ")
        ));
    }
    let all: u64 = asked.values().sum();
    eprintln!(
        "elab-smoke: {} checks passed, {all} questions to the native engine",
        results.len()
    );
    Ok(())
}

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let mut lean = root.join("target/slean-toolchain/bin/lean");
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean" => lean = PathBuf::from(args.next().ok_or("--lean: a path")?),
            other => return Err(format!("elab-smoke: unknown argument {other}\n{USAGE}")),
        }
    }
    if !lean.is_file() {
        return Err(format!(
            "elab-smoke: {} is missing: run `cargo xtask slean` first",
            lean.display()
        ));
    }
    smoke(&root, &lean, LIMIT)
}

/// pre-push's part (spec 004 DEC-12): the check, when the commits since `base` touch the
/// elaborator's sources and `target/slean-toolchain` was built from this tree. What did not run and why,
/// when they do and it wasn't.
pub fn pre_push(root: &Path, changed: &[&str]) -> Result<Option<String>, String> {
    if !touches_elab(changed) {
        return Ok(None);
    }
    let toolchain = root.join("target/slean-toolchain");
    // Built from this tree, as the oracle requires of what it tests (spec 040 FR19).
    let fresh = crate::util::source_key(root)
        .and_then(|k| crate::util::check_build_stamp(&toolchain, &k))
        .is_ok();
    if !fresh {
        return Ok(Some(format!(
            "elab-smoke, though the commits touch the elaborator: {} is not built from this tree (`cargo xtask slean`, then `cargo xtask elab-smoke`)",
            toolchain.display()
        )));
    }
    eprintln!("pre-push: elab-smoke (spec 004 DEC-12)");
    let lean = toolchain.join("bin/lean");
    smoke(root, &lean, LIMIT_BESIDE_OTHERS).map(|()| None)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 DEC-12: the commits that get the smoke check are those touching the meta arena or
    /// slean-lean's elaborator, meta, match, simp, sym, tactic and grind sources; others do not.
    #[test]
    fn elaborator_changes_get_the_smoke_check() {
        assert!(touches_elab(&["ports/slean-meta-arena/src/defeq.rs"]));
        assert!(touches_elab(&[
            "xtask/src/main.rs",
            "ports/slean-lean/src/meta/whnf.rs"
        ]));
        assert!(touches_elab(&[
            "ports/slean-lean/src/tactic_meta/elab/tactic/try.rs"
        ]));
        assert!(touches_elab(&["ports/slean-lean/src/meta_match/mod.rs"]));
        assert!(!touches_elab(&["ports/slean-lean/src/env/pack_read.rs"]));
        assert!(!touches_elab(&["ports/slean-lean/src/metaprogram.rs"]));
        assert!(!touches_elab(&[
            "engines/slean-kernel/src/nbe/mod.rs",
            "specs/004/spec.md"
        ]));
        // Without a toolchain of the tree the check says that it did not run.
        let bare = std::env::temp_dir().join("slean-no-such-tree");
        let left = pre_push(&bare, &["ports/slean-meta-arena/src/defeq.rs"]).unwrap();
        assert!(left.is_some_and(|l| l.starts_with("elab-smoke, ")));
        assert_eq!(pre_push(&bare, &["xtask/src/main.rs"]), Ok(None));
    }

    /// spec 004 FR71, DEC-12: a check whose file isn't there fails the whole, each of the fifteen. (Where a checkout had no
    /// `target/lean4`, Lean's seven tests were left out, and "8 checks passed" was all that it said.)
    #[test]
    fn a_smoke_check_without_its_file_fails() {
        let root = std::env::temp_dir().join(format!("slean-elab-smoke-{}", std::process::id()));
        let all = every_check(&root, &root);
        assert_eq!(all.len(), 15);
        for c in &all {
            std::fs::create_dir_all(c.file().parent().unwrap()).unwrap();
            std::fs::write(c.file(), "").unwrap();
        }
        assert_eq!(checks(&root, &root).map(|c| c.len()), Ok(15));
        for c in &all {
            std::fs::remove_file(c.file()).unwrap();
            let e = checks(&root, &root).map(|c| c.len()).unwrap_err();
            assert!(e.contains(&c.name) && e.contains("1 of 15"), "{e}");
            std::fs::write(c.file(), "").unwrap();
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 027 FR42: a question that lost its quick case is named (the count the modules had without
    /// `unfoldDefinition?`'s), and so is a kind that the table hasn't. The table's own counts, a
    /// quarter more, and a few hundred of a rare or a new kind pass.
    #[test]
    fn a_question_asked_too_often_is_named() {
        let log = |n: &[(&str, u64)]| {
            let line = |(k, n): &(&str, u64)| {
                format!(
                    "a message\n{k}-native: answered {}, stuck 0, Obj engine 0 (native 1.0 ms)\n\
                     {k}-native: answered {}, stuck 2, Obj engine 0 (native 9.0 ms)\n",
                    n / 2,
                    n.saturating_sub(2)
                )
            };
            questions(&n.iter().map(line).collect::<String>())
        };
        assert_eq!(asked_too_often(&log(&QUESTIONS)), Vec::<String>::new());
        let more: Vec<_> = QUESTIONS.iter().map(|&(k, n)| (k, n + n / 4)).collect();
        assert_eq!(asked_too_often(&log(&more)), Vec::<String>::new());
        let rare = log(&[("whnfCore", 900), ("a new kind", 900)]);
        assert_eq!(asked_too_often(&rare), Vec::<String>::new());
        let lost = log(&[
            ("whnf", 45_234),
            ("unfoldDefinition?", 87_491),
            ("inferType", 5_000),
        ]);
        let says = |kind| QUESTIONS.iter().find(|q| q.0 == kind).unwrap().1;
        let unfold = says("unfoldDefinition?");
        assert_eq!(
            asked_too_often(&lost),
            [
                "`inferType` 5000 times, where the table says 0".to_string(),
                format!("`unfoldDefinition?` 87491 times, where the table says {unfold}"),
            ]
        );
    }
}
