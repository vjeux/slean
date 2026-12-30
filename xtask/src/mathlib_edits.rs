//! spec 004 FR76: Mathlib built by one `lake build`, as a user of Mathlib does: its dependencies are the
//! `.olean` files of Mathlib's cache, and its modules share Lake's process, many at a time. First all of
//! it, and a project that imports it; then two of its modules are edited, several times in a row, with a
//! build after each edit. Every module of the first build, and every one that stock Lean or slean built
//! again after an edit, is compared with what stock Lean's `lake build` made of the same text. Last, one
//! of them is opened in the editor and edited near its top.
//!
//! Dec 21: from the second module on, a process read another extension's state through native code of
//! Mathlib's (it kept the first module's extension indexes), and `lake build` crashed on every edit of
//! `Mathlib/Algebra/Group/Basic.lean`; a fix beside it deadlocked the first build. Every check of
//! Mathlib's modules compiled each by a `lean` of its own.

use crate::lsp_replay::Lsp;
use crate::util::{Args, repo_root};
use slean_base::names::{self, Name};
use slean_base::part::Part;
use slean_oracle::process::{self, Exit, Spec, Usage};
use slean_oracle::toolchain::{Reference, clean_env};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  mathlib-edit-check [--toolchain DIR] [--edits-only]
      Builds all of Mathlib with the slean toolchain's `lake build` (default target/slean-toolchain),
      in a copy with the dependencies' .olean files of Mathlib's cache and an empty cache of its own,
      and a project of 20 modules that import it, as stock Lean does too; then edits two of its
      modules six times in all and builds again after each edit (--edits-only builds only what the
      edits need first, and no project), and edits an opened one in the editor. Fails when a build
      does or stands still, when the editor says something else than stock Lean's or takes longer
      than stock Lean's to answer the edit, when a module that
      slean or stock Lean built is not what stock Lean makes of the same text, when one ran in a
      `lean` of its own, when the project costs twice stock Lean's processor time, and when all of
      Mathlib costs a quarter more than its cheapest build on this machine (spec 004 FR76). Needs
      the oracle's Mathlib (`cargo xtask oracle
      mathlib-modules --cycle`, once).
";

/// What is built after each edit.
const TARGET: &str = "Mathlib.Data.Matrix.Basic";

/// The edit of [`TARGET`] in the editor: parentheses around this line of a proof, a fifth down the file.
const TYPED: &str = "simp_rw [scalar_apply, ← smul_eq_diagonal_mul, ← op_smul_eq_mul_diagonal]";

/// The modules edited, in order, each as many times as said: a second edit in a row found what a first
/// did not.
const EDITS: &[(&str, usize)] = &[
    ("Mathlib.Algebra.Group.Basic", 4),
    ("Mathlib.Order.Basic", 2),
];

/// The resident memory a `lake build` on every processor may take, in KiB: 128 GiB (the oracle's own limit,
/// 16 GiB, is one `lean`'s; 192 threads took 30, Dec 21).
pub(crate) const BUILD_RSS_KB: u64 = 128 << 20;

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["toolchain"])?;
    let whole = !args.has("edits-only");
    let root = repo_root();
    let toolchain = match args.value("toolchain") {
        Some(t) => std::path::absolute(t).map_err(|e| format!("{t}: {e}"))?,
        None => root.join("target/slean-toolchain"),
    };
    let scratch = root.join("target/mathlib-edits");
    let _ = std::fs::remove_dir_all(&scratch);
    let work = crate::oracle::work_dir(None);
    let (sources, built) = (work.join("src/mathlib4"), work.join("mathlib-modules"));
    // (the third is a link to the first, by its whole path. In a copy from another machine it leads nowhere, and stock Lake finds that out once
    // slean has built all of Mathlib: Dec 26.)
    for (dir, what) in [
        (sources.join(".lake/packages"), "packages"),
        (built.join(".lake/build"), "stock build"),
        (built.join(".lake/packages"), "packages of the stock build"),
    ] {
        if !dir.is_dir() {
            return Err(format!(
                "{}: no {what} of Mathlib (run `cargo xtask oracle mathlib-modules --cycle` once)",
                dir.display()
            ));
        }
    }
    let at = |p: std::fs::DirEntry| p.path().join(".lake/build/lib/lean");
    let packages = std::fs::read_dir(sources.join(".lake/packages"));
    let packages: Vec<PathBuf> = packages.into_iter().flatten().flatten().map(at).collect();
    slean_oracle::modules::holds_none_of_sleans(&packages)?;
    // slean's side: the sources alone, and the packages with what Mathlib's cache holds of them.
    let own = scratch.join("mathlib4");
    copy(&sources, &own, &[".git", ".lake"])?;
    copy(
        &sources.join(".lake/packages"),
        &own.join(".lake/packages"),
        &[],
    )?;
    // Stock Lean's: the oracle's Mathlib as stock Lake built it.
    let stock = scratch.join("stock");
    copy(&built, &stock, &[])?;
    let reference = Reference::locate(None, false, &scratch)?;
    reference.check_project(&stock)?;
    let check = Check {
        toolchain,
        own,
        stock,
        scratch,
        reference,
    };
    check.run(whole)
}

/// A build's cost, for a line.
fn cost(u: &Usage) -> String {
    let hours = (u.user_s + u.sys_s) / 3600.0;
    let gb = u.max_rss_kb as f64 / (1 << 20) as f64;
    let counted = u.instructions.map_or(String::new(), |n| {
        format!(", {:.0} G instructions", n as f64 / 1e9)
    });
    format!(
        "{:.0} s, {hours:.1} core-hours{counted}, {gb:.1} GB",
        u.wall_s
    )
}

/// spec 004 FR76, spec 040 FR101: what to say when a build of all of Mathlib, which cost `now`, costs a
/// quarter more than the cheapest one on this machine so far, which `lowest` keeps. Dec 22: a landing had
/// every module of Mathlib load its imports anew, in a `lean` of its own. (Whoever approves a
/// slower one deletes the file.)
fn slower_than_the_lowest(lowest: &Path, now: &Usage) -> Result<Option<String>, String> {
    let before = std::fs::read(lowest).ok();
    let before: Option<Usage> = before.and_then(|b| serde_json::from_slice(&b).ok());
    let (Some(n), was) = (now.instructions, before.and_then(|b| b.instructions)) else {
        println!(
            "mathlib-edit-check: this build's instructions were not counted: compared with none"
        );
        return Ok(None);
    };
    if let (Some(b), Some(was)) = (before, was) {
        println!(
            "mathlib-edit-check: the cheapest build on this machine: {}",
            cost(&b)
        );
        if slean_oracle::report::is_slower(was, n) {
            return Ok(Some(format!(
                "all of Mathlib is SLOWER to build than before: {}, where {} keeps {}",
                cost(now),
                lowest.display(),
                cost(&b)
            )));
        }
        if was <= n {
            return Ok(None);
        }
    }
    let text = serde_json::to_vec(now).map_err(|e| e.to_string())?;
    std::fs::write(lowest, text).map_err(|e| at(lowest, e))?;
    Ok(None)
}

fn copy(from: &Path, to: &Path, skip: &[&str]) -> Result<(), String> {
    slean_oracle::fetch::copy_tree(from, to, skip)
}

struct Check {
    toolchain: PathBuf,
    /// The workspace slean builds, and stock Lean's.
    own: PathBuf,
    stock: PathBuf,
    scratch: PathBuf,
    reference: Reference,
}

impl Check {
    fn run(&self, whole: bool) -> Result<(), String> {
        let (mut edits, mut compared, mut wrong) = (0, 0, std::collections::BTreeSet::new());
        let (said, usage) = self.build("first", if whole { "Mathlib" } else { TARGET }, true)?;
        let mut also = Vec::from_iter(self.shared_lakes_process("first").err());
        let modules = if whole {
            modules_in(&self.stock.join(".lake/build/lib/lean"), "Mathlib")?
        } else {
            built(&said)
        };
        let differ = self.different(&modules);
        println!(
            "mathlib-edit-check: {} modules built by `lake build` ({}), {} not stock Lean's",
            modules.len(),
            cost(&usage),
            differ.len()
        );
        if whole {
            let lowest = crate::oracle::work_dir(None).join("mathlib-first-build.json");
            also.extend(slower_than_the_lowest(&lowest, &usage)?);
            also.extend(self.a_project()?);
        }
        compared += modules.len();
        wrong.extend(differ);
        self.build("stock-first", TARGET, false)?;
        let mut left = 0;
        for (module, times) in EDITS {
            for _ in 0..*times {
                edits += 1;
                for ws in [&self.own, &self.stock] {
                    let file = source(ws, module);
                    let mut text = std::fs::read_to_string(&file).map_err(|e| at(&file, e))?;
                    text.push_str(&format!(
                        "\npublic theorem slean_edit_{edits} : ({edits} : Nat) = {edits} := rfl\n"
                    ));
                    std::fs::write(&file, text).map_err(|e| at(&file, e))?;
                }
                let t = Instant::now();
                let name = format!("edit-{edits}");
                let ours = built(&self.build(&name, TARGET, true)?.0);
                let secs = t.elapsed().as_secs_f64();
                let theirs = built(&self.build(&format!("stock-{name}"), TARGET, false)?.0);
                // (slean leaves those as they are that asked for nothing of the edit, spec 043 FR34: they're compared all the same, by what stock Lean
                // makes of them)
                let edited = printed(module);
                if !ours.contains(&edited) || !theirs.contains(&edited) || theirs.len() < 2 {
                    return Err(format!(
                        "edit {edits}, of {module}: stock Lean built {} module(s) again and slean {}: the module was to be, and one that imports it by stock Lean",
                        theirs.len(),
                        ours.len()
                    ));
                }
                left += theirs.iter().filter(|m| !ours.contains(m)).count();
                let mut modules = [ours.clone(), theirs.clone()].concat();
                modules.sort();
                modules.dedup();
                let differ = self.different(&modules);
                compared += modules.len();
                println!(
                    "mathlib-edit-check: edit {edits}, of {module}: {} modules built in {secs:.1} s; {} in all, {} not stock Lean's",
                    ours.len(),
                    modules.len(),
                    differ.len()
                );
                wrong.extend(differ);
            }
        }
        // (`main`'s slean leaves some of them, and there it's wrong if none was left; here each is built again, as `looks_elsewhere.rs` says)
        if left != 0 {
            also.push(format!(
                "after {edits} edits of a theorem more slean left {left} module(s) as they were that stock Lean built, and on this version it's to leave none"
            ));
        }
        also.extend(self.in_the_editor()?);
        if !wrong.is_empty() {
            let wrong: Vec<String> = wrong.into_iter().collect();
            also.insert(
                0,
                format!(
                    "these modules are not stock Lean's, built whole or after {edits} edits ({} differences):\n{}",
                    wrong.len(),
                    wrong[..wrong.len().min(20)].join("\n")
                ),
            );
        }
        if !also.is_empty() {
            return Err(also.join("\n"));
        }
        println!(
            "mathlib-edit-check: ok: {compared} modules of `lake build`, after {edits} edits too, all stock Lean's; {left} times one was left as it was that stock Lean built"
        );
        Ok(())
    }

    /// spec 044 FR45: a project as Mathlib's users have one, built by slean and by stock Lean, each over the
    /// Mathlib it built: 20 modules that import all of it, every other one with `module` at its top. What
    /// is wrong with slean's: a module that ran in a `lean` of its own, or twice stock Lean's processor time.
    /// (Dec 22: a package that `Mathlib.Init` imports has modules of Lake's, and each file of such a project
    /// loaded Mathlib in a process of its own.)
    fn a_project(&self) -> Result<Vec<String>, String> {
        const MODULES: usize = 20;
        let mut cpu = Vec::new();
        for (name, mathlib, slean) in [
            ("project", &self.own, true),
            ("stock-project", &self.stock, false),
        ] {
            let ws = self.scratch.join(name);
            write_project(&ws, mathlib, MODULES)?;
            let (said, usage) = self.build_in(&ws, name, "P", slean)?;
            let modules = built(&said);
            if modules.len() != MODULES {
                return Err(format!("{name}: {MODULES} modules, and built {modules:?}"));
            }
            cpu.push(usage.user_s + usage.sys_s);
            println!(
                "mathlib-edit-check: a project of {MODULES} modules over Mathlib, by {}: {:.1} s, {:.0} s of processor time",
                if slean { "slean" } else { "stock Lean" },
                usage.wall_s,
                usage.user_s + usage.sys_s
            );
        }
        let mut wrong = Vec::from_iter(self.shared_lakes_process("project").err());
        if cpu[0] > 2.0 * cpu[1] {
            wrong.push(format!(
                "a project of {MODULES} modules over Mathlib takes {:.0} s of processor time, stock Lean's {:.0}",
                cpu[0], cpu[1]
            ));
        }
        Ok(wrong)
    }

    /// spec 043 FR21: [`TARGET`] opened in the editor and edited near its top, by slean and by stock Lean. What is
    /// wrong with slean's: that it says something else after the edit, or takes longer for it than stock Lean's.
    ///
    /// The limit was a third of what opening the file took, and is to be that again once the splice goes on
    /// after a command that it elaborated again. Now it ends at the first command below the edit that read the
    /// file's text (spec 043 FR23), and one of Mathlib's does a few commands on, so that most of the file is
    /// elaborated again. (Dec 22: Mathlib's linter of overlapping instances fills a cache while the file is
    /// opened, and the first edit elaborated every command again whose linters had written it.)
    fn in_the_editor(&self) -> Result<Option<String>, String> {
        let limit = Duration::from_secs(600);
        let (mut said, mut took) = (Vec::new(), Vec::new());
        for (ws, toolchain) in [
            (&self.own, &self.toolchain),
            (&self.stock, &self.reference.dir),
        ] {
            let file = source(ws, TARGET);
            let text = std::fs::read_to_string(&file).map_err(|e| at(&file, e))?;
            let edited = text.replacen(TYPED, &format!("({TYPED})"), 1);
            if edited == text {
                return Err(format!("{}: no line {TYPED:?}", file.display()));
            }
            let packages = ws.join(".lake/packages");
            let mut libraries = vec![ws.join(".lake/build/lib/lean")];
            for p in std::fs::read_dir(&packages).map_err(|e| at(&packages, e))? {
                let p = p.map_err(|e| at(&packages, e))?.path();
                libraries.push(p.join(".lake/build/lib/lean"));
            }
            let search = std::env::join_paths(libraries).map_err(|e| e.to_string())?;
            let env = [("LEAN_PATH".to_string(), search.to_string_lossy().into())];
            let mut lsp = Lsp::start(&toolchain.join("bin/lean"), &[], ws, &env, None)?;
            lsp.initialize(ws, limit)?;
            let uri = format!("file://{}", file.display());
            for (version, text) in [(1, text), (2, edited)] {
                let t = Instant::now();
                lsp.send_version(&uri, version, &text)?;
                let (time, diagnostics) = lsp.processed(&uri, version, t, limit)?;
                took.push(time.as_secs_f64());
                said.push(crate::lsp_replay::sorted(&diagnostics));
            }
            lsp.stop();
        }
        println!(
            "mathlib-edit-check: {TARGET} opened in the editor in {:.2} s, an edit near its top answered in {:.2}; stock Lean's {:.2} and {:.2}",
            took[0], took[1], took[2], took[3]
        );
        if said[1] != said[3] {
            return Ok(Some(format!(
                "after an edit of {TARGET} the editor says {:?}, stock Lean's {:?}",
                said[1], said[3]
            )));
        }
        Ok((took[1] > took[3]).then(|| {
            format!(
                "an edit of {TARGET} takes {:.2} s in the editor, stock Lean's {:.2}",
                took[1], took[3]
            )
        }))
    }

    /// [`Check::build_in`] slean's Mathlib, or stock Lean's.
    fn build(&self, name: &str, target: &str, slean: bool) -> Result<(String, Usage), String> {
        let ws = if slean { &self.own } else { &self.stock };
        self.build_in(ws, name, target, slean)
    }

    /// `lake build` of `target` in the workspace `ws`, by slean or by stock Lean, with a user's settings but
    /// for downloads: what it said and what it cost, or how it failed.
    fn build_in(
        &self,
        ws: &Path,
        name: &str,
        target: &str,
        slean: bool,
    ) -> Result<(String, Usage), String> {
        let out = self.scratch.join(format!("{name}.log"));
        let bin = self.toolchain.join("bin");
        let lake = if slean {
            let search = format!("{}:/usr/bin:/bin", bin.display());
            clean_env(Spec::new(bin.join("lake"), ws))
                .env("PATH", search)
                .env("SLEAN_CDN", "0")
                .env(
                    "SLEAN_LOG",
                    format!("own-process={}", self.own_process_log(name).display()),
                )
        } else {
            self.reference.spec("lake", ws)
        };
        let side = if slean { "own" } else { "stock" };
        let mut lake = lake
            .args(["build", target])
            .env("CI", "1")
            .env("XDG_CACHE_HOME", self.scratch.join(format!("cache-{side}")))
            .timeout(Duration::from_secs(3600));
        lake.max_rss_kb = BUILD_RSS_KB;
        lake.perf = process::perf_here();
        let ran = process::run(&lake, &out).map_err(|e| e.to_string())?;
        let exit = ran.exit;
        let said = std::fs::read_to_string(&out).unwrap_or_default();
        if exit != Exit::Code(0) {
            let lines: Vec<&str> = said.lines().collect();
            return Err(format!(
                "{name}: `lake build {target}` of {}: {exit}\n{}\n  (the whole output: {})",
                if slean { "slean" } else { "stock Lean" },
                lines[lines.len().saturating_sub(12)..].join("\n"),
                out.display()
            ));
        }
        Ok((said, ran.usage))
    }

    /// Where the build `name` logs the modules it runs in a `lean` of their own.
    fn own_process_log(&self, name: &str) -> PathBuf {
        self.scratch.join(format!("{name}-own-process.log"))
    }

    /// spec 044 FR45: an error that names each module which the build `name` ran in a `lean` of its own, but for `unsafe`
    /// code of its own (FR50): none of Mathlib's needs one, nor one of a project over it, and a module they all import
    /// that did would have every one of them load its imports anew.
    fn shared_lakes_process(&self, name: &str) -> Result<(), String> {
        let log = std::fs::read_to_string(self.own_process_log(name)).unwrap_or_default();
        let lines = log
            .lines()
            .filter(|l| !l.ends_with(": it names unsafe code"));
        let lines: Vec<&str> = lines.collect();
        match lines.len() {
            0 => Ok(()),
            n => Err(format!(
                "{n} modules ran in a `lean` of their own, not in Lake's process:\n{}",
                lines[..n.min(20)].join("\n")
            )),
        }
    }

    /// The modules of `modules` that slean's workspace holds otherwise than stock Lean's, each with its
    /// first difference, but for a listed one that differs as its entry says (spec 040 FR88), and one that stock
    /// Lean writes as slean did when it compiles it again (FR120).
    fn different(&self, modules: &[Name]) -> Vec<String> {
        let next = AtomicUsize::new(0);
        let list = slean_oracle::deferred::parse(slean_oracle::differences::LIST);
        let known = |m: &Name, why: &str| {
            slean_oracle::differences::is_known_module(&list, &m.to_string(), why)
        };
        let one = |m: &Name| -> Result<(), String> {
            let stock = self.stock.join(".lake/build/lib/lean");
            let theirs: Vec<(Part, PathBuf)> = Part::DATA
                .iter()
                .map(|p| (*p, slean_base::modname::path(&stock, m, *p)))
                .filter(|(_, f)| f.is_file())
                .collect();
            slean_oracle::olean_store::equivalent_parts(&theirs, &self.own_parts(m)?)?;
            Ok(())
        };
        let varies = |m: &Name| -> Result<bool, String> {
            let lib = self.stock.join(".lake/build/lib/lean");
            let trace = slean_base::modname::path(&lib, m, Part::Olean).with_extension("trace");
            let (env, limit) = ([("CI".into(), "1".into())], Duration::from_secs(3600));
            let task = slean_oracle::modules::task_of_trace(&m.to_string(), &trace, &env, limit)?;
            let own = self.own_parts(m)?;
            let same = |outs: &[(String, PathBuf)]| {
                let part = |p: &Part| {
                    let out = outs.iter().find(|(name, _)| name == p.ext())?;
                    out.1.is_file().then(|| (*p, out.1.clone()))
                };
                let theirs: Vec<(Part, PathBuf)> = Part::DATA.iter().filter_map(part).collect();
                let same = slean_oracle::olean_store::equivalent_parts(&theirs, &own);
                Ok::<_, String>(same.ok().map(drop))
            };
            let scratch = self.scratch.join("again");
            let lean = self.reference.bin("lean");
            let found = slean_oracle::modules::reference_writes(&lean, &task, &scratch, &same)?;
            if let Some((times, ())) = found {
                println!(
                    "mathlib-edit-check: {m}: stock Lean writes it in more than one way, slean's after {times} more compiles (spec 040 FR120)"
                );
            }
            Ok(found.is_some())
        };
        let threads = slean_base::concurrency::budget().min(modules.len()).max(1);
        let mut wrong: Vec<(Name, String)> = slean_base::sync::scope(|s| {
            let workers: Vec<_> = (0..threads)
                .map(|_| {
                    s.spawn(|| {
                        let mut wrong = vec![];
                        while let Some(m) = modules.get(next.fetch_add(1, Ordering::Relaxed)) {
                            if let Err(e) = one(m)
                                && !known(m, &e)
                            {
                                wrong.push((m.clone(), e));
                            }
                        }
                        wrong
                    })
                })
                .collect();
            workers
                .into_iter()
                .flat_map(|w| w.join().expect("a comparison panicked"))
                .collect()
        });
        wrong.sort();
        // (a few of them only: where many differ, it's by something of slean's)
        if wrong.len() <= slean_oracle::modules::MODULES {
            wrong.retain(|(m, _)| {
                !varies(m).unwrap_or_else(|e| {
                    println!("mathlib-edit-check: {m}: {e}");
                    false
                })
            });
        }
        wrong
            .into_iter()
            .map(|(m, why)| format!("{m}: {why}"))
            .collect()
    }

    /// The `.olean` parts `module` has in slean's workspace, wherever it is held, as files.
    fn own_parts(&self, module: &Name) -> Result<Vec<(Part, PathBuf)>, String> {
        let lib = self.own.join(".lake/build/lib/lean");
        let held = slean_pack::held::find(&lib, module)
            .ok_or_else(|| format!("{}: slean built no such module", lib.display()))?;
        let mut out = Vec::new();
        for (part, bytes) in slean_pack::held::module_files(&held)? {
            if !Part::DATA.contains(&part) {
                continue;
            }
            let f = slean_base::modname::path(&self.scratch.join("parts"), module, part);
            let dir = f.parent().unwrap_or(&self.scratch);
            std::fs::create_dir_all(dir).map_err(|e| at(dir, e))?;
            std::fs::write(&f, bytes).map_err(|e| at(&f, e))?;
            out.push((part, f));
        }
        Ok(out)
    }
}

/// Writes the file `name` of the workspace at `ws`.
fn write(ws: &Path, name: &str, text: &str) -> Result<(), String> {
    let file = ws.join(name);
    std::fs::create_dir_all(file.parent().unwrap_or(ws))
        .and_then(|()| std::fs::write(&file, text))
        .map_err(|e| at(&file, e))
}

/// Writes at `ws` a workspace of `n` modules that import all of the Mathlib at `mathlib` ([`write_workspace`]).
fn write_project(ws: &Path, mathlib: &Path, n: usize) -> Result<(), String> {
    write_workspace(ws, mathlib, "P")?;
    for i in 0..n {
        let import = ["import Mathlib", "module\n\npublic import Mathlib"][i % 2];
        let text = format!(
            "{import}\n\ntheorem a{i} (x : ℝ) (h : 0 < x) : 0 < x ^ 2 + {i} := by positivity\nexample : (2 : ℕ) ^ {i} * 3 < 5 ^ {i} * 4 := by norm_num\n"
        );
        write(ws, &format!("P/A{i}.lean"), &text)?;
    }
    Ok(())
}

/// Writes at `ws` a workspace whose library `library` has the modules in its directory of that name, still empty, over the Mathlib at
/// `mathlib`, whose packages it shares: no network is asked for one.
pub(crate) fn write_workspace(ws: &Path, mathlib: &Path, library: &str) -> Result<(), String> {
    let read = |name: &str| {
        let file = mathlib.join(name);
        std::fs::read_to_string(&file).map_err(|e| at(&file, e))
    };
    let dir = mathlib.display();
    write(ws, "lean-toolchain", &read("lean-toolchain")?)?;
    let config = format!(
        "name = \"project\"\n\n[[require]]\nname = \"mathlib\"\npath = \"{dir}\"\n\n[[lean_lib]]\nname = \"{library}\"\nglobs = [\"{library}.+\"]\n"
    );
    write(ws, "lakefile.toml", &config)?;
    let mut manifest: serde_json::Value = serde_json::from_str(&read("lake-manifest.json")?)
        .map_err(|e| format!("{dir}/lake-manifest.json: {e}"))?;
    let packages = manifest["packages"]
        .as_array_mut()
        .ok_or_else(|| format!("{dir}/lake-manifest.json: no packages"))?;
    for p in packages.iter_mut() {
        p["inherited"] = true.into();
    }
    packages.push(serde_json::json!({
        "type": "path",
        "name": "mathlib",
        "scope": "",
        "dir": mathlib,
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.lean",
        "inherited": false,
    }));
    manifest["name"] = "project".into();
    manifest["packagesDir"] = format!("{dir}/.lake/packages").into();
    write(ws, "lake-manifest.json", &manifest.to_string())?;
    let modules = ws.join(library);
    std::fs::create_dir_all(&modules).map_err(|e| at(&modules, e))
}

fn at(p: &Path, e: std::io::Error) -> String {
    format!("{}: {e}", p.display())
}

/// `Mathlib.Order.Basic` as `Mathlib/Order/Basic`, its files' path without a suffix.
fn source(ws: &Path, module: &str) -> PathBuf {
    let file = slean_base::modname::stem(&printed(module));
    ws.join(file).with_extension("lean")
}

/// The module whose name is printed so.
fn printed(module: &str) -> Name {
    slean_base::names::printed(module).collect()
}

/// The modules whose `.olean` files the library directory `lib` holds, those of the library `name`.
fn modules_in(lib: &Path, name: &str) -> Result<Vec<Name>, String> {
    let mut found = vec![printed(name)];
    let mut dirs = vec![(lib.join(name), printed(name))];
    while let Some((dir, prefix)) = dirs.pop() {
        for e in std::fs::read_dir(&dir).map_err(|e| at(&dir, e))? {
            let p = e.map_err(|e| at(&dir, e))?.path();
            let Some(stem) = p.file_stem().and_then(|s| s.to_str()) else {
                continue;
            };
            let module = prefix.with(names::Part::Str(stem));
            if p.is_dir() {
                dirs.push((p, module));
            } else if p.extension().is_some_and(|e| e == "olean") {
                found.push(module);
            }
        }
    }
    found.sort();
    Ok(found)
}

/// The modules a `lake build` says it built, in the order it did.
pub(crate) fn built(said: &str) -> Vec<Name> {
    said.lines()
        .filter_map(|l| l.split_once("] Built ")?.1.split_whitespace().next())
        .filter(|m| !m.contains(':'))
        .map(printed)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR76: the check compares the modules a build says it built, objects and libraries
    /// left out.
    #[test]
    fn a_mathlib_edit_counts_what_was_built() {
        let said = "✔ [1761/2462] Built Mathlib.Algebra.Group.Basic (2.5s)\n\
                    ✔ [1762/2462] Built Mathlib.Algebra.Group.Basic:c.o (1s)\n\
                    ⚠ [1763/2462] Built Mathlib.GroupTheory.GroupAction.DomAct.Basic (1.1s)\n\
                    warning: x.lean:1:2: Built nothing\n\
                    Build completed successfully (2462 jobs).\n";
        let modules = [
            "Mathlib.Algebra.Group.Basic",
            "Mathlib.GroupTheory.GroupAction.DomAct.Basic",
        ];
        assert_eq!(built(said), modules.map(printed));
        assert!(built("Build completed successfully (2462 jobs).\n").is_empty());
    }

    /// spec 004 FR76: a build of all of Mathlib that costs a quarter more than the cheapest so far is said
    /// to, with both, each time; a fifth more each time is too; one whose instructions weren't
    /// counted changes nothing.
    #[test]
    fn a_slower_build_of_mathlib_is_said_to_be() {
        let lowest = std::env::temp_dir().join(format!("slean-first-build-{}", std::process::id()));
        let _ = std::fs::remove_file(&lowest);
        let build = |giga: Option<u64>| {
            let mut u = Usage::wall(Duration::from_secs(400));
            u.instructions = giga.map(|g| g * 1_000_000_000);
            slower_than_the_lowest(&lowest, &u).unwrap()
        };
        assert_eq!(build(None), None);
        assert_eq!(build(Some(110_000)), None);
        assert_eq!(build(Some(100_000)), None);
        assert_eq!(build(Some(120_000)), None);
        assert_eq!(build(None), None);
        for _ in 0..2 {
            let said = build(Some(140_000)).unwrap();
            assert!(
                said.contains("140000 G") && said.contains("100000 G"),
                "{said}"
            );
        }
        assert_eq!(build(Some(99_000)), None);
        std::fs::remove_file(&lowest).unwrap();
    }

    /// spec 004 FR76: all of a library's modules are those it has `.olean` files of, in any
    /// directory, its root included and other libraries' left out.
    #[test]
    fn a_librarys_modules_are_its_olean_files() {
        let lib =
            std::env::temp_dir().join(format!("slean-mathlib-modules-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&lib);
        std::fs::create_dir_all(lib.join("M/A")).unwrap();
        for f in [
            "M.olean",
            "M/A.olean",
            "M/A/B.olean",
            "M/A/B.olean.private",
            "M/A/C.ilean",
            "N.olean",
        ] {
            std::fs::write(lib.join(f), "").unwrap();
        }
        let modules = ["M", "M.A", "M.A.B"].map(printed);
        assert_eq!(modules_in(&lib, "M").unwrap(), modules);
        assert!(modules_in(&lib, "N").is_err());
        let _ = std::fs::remove_dir_all(&lib);
    }
}
