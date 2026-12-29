//! spec 040 FR136, spec 014 FR111: what `decide` hands the kernel, and a machine of slean's runs there, is held to the proof that it's right (`cargo
//! xtask oracle decide-runs`).
//!
//! Stock Lean builds the proof (`proofs/kernel-decide`), and with it a checker that's proved. slean's kernel checks all of Mathlib, or of Lean's library, and each question
//! that its machine is asked there is written down with its program and its run. The checker holds these to the proof, and stock Lean's kernel is asked whether
//! the question is a `Bool` that comes to what the machine said. The proof goes by rules, and each of their steps has to be one of Lean's kernel's: that
//! is asked, too, about steps at random in environments made at random, right ones and such as a wrong import may have (`tests/decide-runs/Rules.lean`).
//!
//! In Mathlib every text is one constructor's, and so much else is as in Lean's library. So the machine is held to the proof over other preludes, too, made at
//! random (`tests/kernel-fuzz/preludes.lean`).

use slean_oracle::asked::Cases;
use slean_oracle::machine::cpus;
use slean_oracle::process::{self, Exit, Spec};
use slean_oracle::room::{self, GIB};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::rt::run_capture;

/// The theorems of the proof that are printed with the axioms they rest on.
const THEOREMS: usize = 8;
/// How many environments a run makes when it isn't told.
const CASES: usize = 2000;
/// Those that one process makes, how many terms over each, and how many steps of each term at most.
const CHUNK: u64 = 50;
const TERMS: u64 = 24;
const STEPS: u64 = 14;
/// Wrong environments in which the laws of a theory are asked, too: some have to break there, or nobody would see one that breaks elsewhere.
const LAWLESS: u64 = 60;
/// Over a wrong import stock Lean's kernel can go round in circles or take all memory. Past these its process is ended, nothing is known of that
/// environment, and another process makes those behind it. (A piece takes some seconds and half a GiB.)
const LIMIT: Duration = Duration::from_secs(60);
const MEMORY: u64 = 3 << 20;
/// Past it a check of modules, or a build, hangs.
const WHOLE: Duration = Duration::from_secs(1800);
/// How many of those that are wrong are shown.
const SHOWN: usize = 10;
/// The modules of Lean's library that are programs.
const LEANS_PROGRAMS: [&str; 5] = ["LakeMain", "LeanChecker", "LeanExport", "LeanIR", "Leanc"];
/// One prelude that isn't Lean's for so many environments, and how many closed `Bool`s are drawn over it (`EACH` in the generator).
const TO_A_PRELUDE: u64 = 50;
const OVER_ONE: u64 = 25;

/// What the random test said, added up.
#[derive(Debug, Default, PartialEq, Eq)]
struct Sums {
    environments: u64,
    steps: u64,
    laws: u64,
    /// The steps of which stock Lean's kernel says nothing: it ends with an error over both terms, or at a limit.
    unknown: u64,
    /// What it denies, by its environment: a step, a law over a right one, an end over a right one that it doesn't have.
    wrong: BTreeMap<u64, String>,
}

/// The numbers in `text`.
fn numbers(text: &str) -> impl Iterator<Item = u64> + '_ {
    let all = text.split(|c: char| !c.is_ascii_digit());
    all.filter_map(|n| n.parse().ok())
}

impl Sums {
    /// Adds what one process wrote. Gives the environment that it began last.
    fn add(&mut self, log: &str) -> Option<u64> {
        let mut last = None;
        for l in log.lines() {
            let (what, rest) = l.split_once(' ').unwrap_or_default();
            // `RED rule at 7 right: …`, `SILENT at 7 forged, K by any steps: …`
            let head = l.split(": ").next().unwrap_or_default();
            let at = head.split_once(" at ").and_then(|(_, n)| numbers(n).next());
            match (what, at) {
                ("at", _) => {
                    last = numbers(rest).next();
                    self.environments += 1;
                }
                ("RED" | "LAW", Some(at)) => {
                    self.wrong.entry(at).or_insert_with(|| l.to_string());
                }
                ("SILENT", Some(at)) if head.contains(" right") => {
                    self.wrong.entry(at).or_insert_with(|| l.to_string());
                }
                ("NONE", _) => self.unknown += 1,
                // `asked [delta 3, beta 5]; denied 0; …`, `laws [arg 7]; …`
                ("asked", _) => {
                    self.steps += numbers(rest.split(']').next().unwrap_or_default()).sum::<u64>()
                }
                ("laws", _) => {
                    self.laws += numbers(rest.split(']').next().unwrap_or_default()).sum::<u64>()
                }
                _ => {}
            }
        }
        last
    }
}

/// How many questions slean's check of modules asked, by its last words; an error where one of them isn't right, the check ended with another `code` than
/// 0, or, with `any`, there was none.
fn followed(code: i32, said: &str, any: bool) -> Result<u64, String> {
    let sum = said.lines().find(|l| l.contains(" questions: "));
    let right = sum.is_some_and(|l| l.ends_with("; 0 not right"));
    let n = sum.and_then(|l| numbers(l).next()).unwrap_or(0);
    match (code, sum) {
        (0, _) if right && (n > 0 || !any) => Ok(n),
        (_, Some(sum)) => Err(format!("{}{sum} (it ended with {code})", wrong_ones(said))),
        (_, None) => Err(format!("it ended with {code}, and no question: {said}")),
    }
}

/// How many questions stock Lean found right, by what `questions` said; an error where one isn't.
fn right_by_stock(said: &str) -> Result<u64, String> {
    // (a name could have such words, so it's the last line)
    let sum = said.lines().last().unwrap_or_default();
    match numbers(sum).collect::<Vec<_>>()[..] {
        [all, right, 0, 0] if all == right && sum.contains(" questions, ") => Ok(all),
        _ => Err(format!("{}{sum}", wrong_ones(said))),
    }
}

fn wrong_ones(said: &str) -> String {
    let is = |l: &&str| l.starts_with("not right: ") || l.starts_with("at a limit: ");
    let lines = said.lines().filter(is).take(SHOWN);
    lines.map(|l| format!("{l}\n")).collect()
}

/// The programs that stock Lean made of the proof and of the tests beside it.
struct Built<'a> {
    stock: &'a Path,
    dir: PathBuf,
    /// The proof's checker.
    tie: PathBuf,
    rules: PathBuf,
    questions: PathBuf,
}

impl Built<'_> {
    fn new<'a>(root: &Path, stock: &'a Path, dir: &Path) -> Result<Built<'a>, String> {
        let t0 = Instant::now();
        let proof = dir.join("proofs/kernel-decide");
        let from = root.join("proofs/kernel-decide");
        let out = crate::ir_ownership::build_proofs(&from, stock, &proof)?;
        let proved = crate::proof_check::check_axioms_output(&out)?;
        if proved != THEOREMS {
            return Err(format!(
                "{proved} theorems with their axioms, not {THEOREMS}:\n{out}"
            ));
        }
        let tests = dir.join("tests/decide-runs");
        crate::util::copy_tree(&root.join("tests/decide-runs"), &tests)?;
        crate::ir_ownership::lake_build(stock, &tests)?;
        println!(
            "the proof holds, on Lean's three axioms ({:.0} s)",
            t0.elapsed().as_secs_f64()
        );
        let bin = |of: &Path, name: &str| of.join(".lake/build/bin").join(name);
        Ok(Built {
            stock,
            dir: dir.to_path_buf(),
            tie: bin(&proof, "tie"),
            rules: bin(&tests, "rules"),
            questions: bin(&tests, "questions"),
        })
    }

    /// `PATH` with stock Lean first: its programs ask the `lean` that they find there where it is.
    fn path(&self) -> OsString {
        let rest = std::env::var_os("PATH").unwrap_or_default();
        let dirs = std::iter::once(self.stock.join("bin")).chain(std::env::split_paths(&rest));
        std::env::join_paths(dirs).unwrap_or_default()
    }

    /// The random test over `many` environments of this `kind` from `from` on, or `cases`, with what it wrote.
    fn asks(&self, args: &[String], log: &Path) -> Result<(Exit, String), String> {
        let spec = Spec::new(&self.rules, &self.dir).args(args).timeout(LIMIT);
        let spec = spec.env("PATH", self.path()).env("LEAN_NUM_THREADS", "1");
        let mut spec = spec.env_remove("LEAN_PATH").env_remove("LEAN_SYSROOT");
        spec.max_rss_kb = MEMORY;
        let exit = process::run(&spec, log)?.exit;
        let said = std::fs::read(log).map_err(|e| format!("{}: {e}", log.display()))?;
        Ok((exit, String::from_utf8_lossy(&said).into_owned()))
    }

    /// The environments with these numbers, and those that nothing is known of.
    fn environments(&self, (first, many): (u64, u64), kind: &str, at_once: usize) -> Asked {
        let chunks: Vec<(u64, u64)> = (0..many.div_ceil(CHUNK))
            .map(|k| (first + k * CHUNK, CHUNK.min(many - k * CHUNK)))
            .collect();
        let one = |&(from, many): &(u64, u64)| -> Asked {
            let (mut sums, mut left_out) = (Sums::default(), BTreeMap::new());
            let mut next = from;
            while next < from + many {
                let args = [next, from + many - next, TERMS, STEPS].map(|n| n.to_string());
                let args = args.into_iter().chain(["-".into(), kind.into()]);
                let log = self.dir.join(format!("{kind}-{next}.log"));
                let (exit, said) = self.asks(&args.collect::<Vec<_>>(), &log)?;
                let last = sums.add(&said);
                if matches!(exit, Exit::Code(0 | 1)) {
                    break;
                }
                let last = last.ok_or_else(|| format!("{}: {exit}: {said}", log.display()))?;
                left_out.insert(last, exit.to_string());
                next = last + 1;
            }
            Ok((sums, left_out))
        };
        let (mut sums, mut left_out) = (Sums::default(), BTreeMap::new());
        for its in crate::util::par_map(&chunks, at_once, one) {
            let (more, out) = its?;
            sums.environments += more.environments;
            sums.steps += more.steps;
            sums.laws += more.laws;
            sums.unknown += more.unknown;
            sums.wrong.extend(more.wrong);
            left_out.extend(out);
        }
        Ok((sums, left_out))
    }

    /// slean's kernel checks these modules, and each question of its machine's is held to the proof, and asked of stock Lean. Gives how many there were.
    fn questions(&self, kernel: &Kernel, modules: &Modules) -> Result<u64, String> {
        let t0 = Instant::now();
        let mut path = modules.path.clone();
        path.push(self.stock.join("lib/lean"));
        let all = match self.held_to_the_proof(kernel, &self.dir, "lean", &modules.args, &path)? {
            Came::Right(n) => n,
            Came::Nobody(why) | Came::Wrong(why) => return Err(why),
        };
        println!(
            "{}: the machine and the proof say the same of {all} questions ({:.0} s)",
            modules.name,
            t0.elapsed().as_secs_f64()
        );
        let t0 = Instant::now();
        // (each has all of the modules' constants before it, which take seconds)
        let right = self.asked_of_stock(&self.dir, &modules.names, &modules.path, 10)?;
        if right != all {
            return Err(format!("stock Lean was asked {right} questions of {all}"));
        }
        println!(
            "{}: stock Lean's kernel, too, comes to these ends of them ({:.0} s)",
            modules.name,
            t0.elapsed().as_secs_f64()
        );
        Ok(all)
    }

    /// slean's kernel checks what `args` say, over the modules in `path`; `over`: what these are to it (`RULES_OVER`). Each question of its machine's goes to
    /// the proof's checker, and into a file for stock Lean in `dir`.
    fn held_to_the_proof(
        &self,
        kernel: &Kernel,
        dir: &Path,
        over: &str,
        args: &[String],
        path: &[PathBuf],
    ) -> Result<Came, String> {
        // (over a prelude there are some 30 declarations; over a wrong one a check can go on for ever)
        let is_whole = over == "lean";
        let (threads, timeout, memory) = match is_whole {
            true => (cpus(), WHOLE, u64::MAX),
            false => (1, LIMIT, MEMORY),
        };
        let out = dir.join("questions");
        std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
        let mut all = vec!["--olean".to_string(), "-j".into(), threads.to_string()];
        all.extend(args.iter().cloned());
        all.extend(path.iter().map(|p| p.display().to_string()));
        // (thousands of modules' names are too long for a variable)
        let told = dir.join("check.args");
        std::fs::write(&told, all.join("\n")).map_err(|e| format!("{}: {e}", told.display()))?;
        let mut check = Spec::new(&kernel.program, &kernel.krate)
            .args(["--ignored", "--exact", "--nocapture"])
            .arg("rules::tests::a_checks_questions_are_followed")
            .timeout(timeout)
            .env("CARGO_MANIFEST_DIR", &kernel.krate)
            .env("LEAN_SYSROOT", self.stock)
            .env("RULES_TIE", &self.tie)
            .env("RULES_OUT", &out)
            .env("RULES_OVER", over)
            .env("RULES_CHECK", &told);
        check.max_rss_kb = memory;
        let log = dir.join("check.log");
        let exit = process::run(&check, &log)?.exit;
        let said = std::fs::read(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        let said = String::from_utf8_lossy(&said);
        Ok(match exit {
            Exit::Code(code) => match followed(code, &said, over != "a forged one") {
                Ok(n) => Came::Right(n),
                Err(why) => Came::Wrong(why),
            },
            Exit::Timeout | Exit::Memory if !is_whole => Came::Nobody(exit.to_string()),
            exit => Came::Wrong(format!("{exit}: {}", wrong_ones(&said))),
        })
    }

    /// Stock Lean's kernel is asked the questions that were left in `dir`, by as many processes at once, over the modules `names` in `path`. Gives how many it
    /// was asked; an error where one comes to another end.
    fn asked_of_stock(
        &self,
        dir: &Path,
        names: &[String],
        path: &[PathBuf],
        at_once: usize,
    ) -> Result<u64, String> {
        let named = dir.join("modules");
        std::fs::write(&named, names.join("\n")).map_err(|e| e.to_string())?;
        let mut files: Vec<PathBuf> = Vec::new();
        crate::util::walk(&dir.join("questions"), &mut files);
        files.sort();
        let parts: Vec<(usize, &[PathBuf])> = files
            .chunks(files.len().div_ceil(at_once).max(1))
            .enumerate()
            .collect();
        let path = std::env::join_paths(path).map_err(|e| e.to_string())?;
        let one = |&(k, files): &(usize, &[PathBuf])| {
            let mut cmd = Command::new(&self.questions);
            cmd.arg(&named)
                .args(files)
                .env("PATH", self.path())
                .env("LEAN_PATH", &path)
                .env_remove("LEAN_SYSROOT");
            let log = dir.join(format!("questions-{k}.log"));
            let (_, said) = run_capture(cmd, &log, WHOLE, true)?;
            right_by_stock(&said)
        };
        let mut right = 0;
        for its in crate::util::par_map(&parts, parts.len(), one) {
            right += its?;
        }
        Ok(right)
    }

    /// The same over so many preludes that aren't Lean's, from this one on, each with the closed `Bool`s that `tests/kernel-fuzz/preludes.lean` draws over it:
    /// what a program of the machine's does with types and constants that Lean's library hasn't. Of every four one is mostly about texts, and one a wrong
    /// import. Over that one stock Lean isn't asked: a question can have another type there.
    fn preludes(
        &self,
        root: &Path,
        kernel: &Kernel,
        (first, many): (u64, u64),
        at_once: usize,
    ) -> Result<Preludes, String> {
        let generator = root.join("tests/kernel-fuzz/preludes.lean");
        let one = |&i: &u64| -> Result<Came, String> {
            let dir = self.dir.join(format!("prelude-{i}"));
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let is_forged = is_forged(i);
            let spec = Spec::new(self.stock.join("bin/lean"), &self.dir)
                .arg(&generator)
                .timeout(LIMIT)
                .env("KERNEL_FUZZ_TO", &dir)
                .env("KERNEL_FUZZ_SEED", (i * OVER_ONE).to_string())
                .env("KERNEL_FUZZ_COUNT", OVER_ONE.to_string());
            let mut spec = match i % 4 {
                2 => spec.env("KERNEL_FUZZ_TEXTS", "1"),
                _ if is_forged => spec.env("KERNEL_FUZZ_FORGED", "1"),
                _ => spec,
            };
            spec = spec.env_remove("LEAN_PATH").env_remove("LEAN_SYSROOT");
            spec.max_rss_kb = MEMORY;
            let log = dir.join("make.log");
            match process::run(&spec, &log)?.exit {
                Exit::Code(0) => {}
                Exit::Code(1) => {
                    let said = std::fs::read(&log).unwrap_or_default();
                    let said = String::from_utf8_lossy(&said);
                    return Err(format!("prelude {i}: {}: {said}", generator.display()));
                }
                // (stock Lean comes to a limit that ends it)
                exit => return Ok(Came::Nobody(exit.to_string())),
            }
            let names = [format!("Asked{i}")];
            let args = ["roots", "modules"].map(|o| format!("--{o}={}", names[0]));
            let over = if is_forged {
                "a forged one"
            } else {
                "a prelude"
            };
            let path = [dir.clone()];
            Ok(
                match self.held_to_the_proof(kernel, &dir, over, &args, &path)? {
                    Came::Right(0) if is_forged => Came::Nobody("nobody checks it".into()),
                    Came::Right(n) if !is_forged => {
                        match self.asked_of_stock(&dir, &names, &path, 1) {
                            Ok(all) if all == n => Came::Right(n),
                            Ok(all) => {
                                Came::Wrong(format!("stock Lean was asked {all} questions of {n}"))
                            }
                            Err(why) => Came::Wrong(why),
                        }
                    }
                    came => came,
                },
            )
        };
        let numbers: Vec<u64> = (first..first + many).collect();
        let mut all = Preludes::default();
        for (i, its) in (numbers.iter()).zip(crate::util::par_map(&numbers, at_once, one)) {
            match its? {
                Came::Right(n) if is_forged(*i) => all.forged += n,
                Came::Right(n) => all.right += n,
                Came::Nobody(why) => _ = all.left_out.insert(*i, why),
                Came::Wrong(why) => _ = all.wrong.insert(*i, why),
            }
        }
        Ok(all)
    }
}

/// Whether the prelude of this number is a wrong import.
fn is_forged(i: u64) -> bool {
    i % 4 == 3
}

/// What came of the questions of one check.
enum Came {
    /// So many are right.
    Right(u64),
    /// Nobody asked them all: why.
    Nobody(String),
    /// One isn't right: why.
    Wrong(String),
}

/// What came of those over all preludes, by the prelude's number.
#[derive(Default)]
struct Preludes {
    right: u64,
    forged: u64,
    left_out: BTreeMap<u64, String>,
    wrong: BTreeMap<u64, String>,
}

/// slean-kernel's own tests, whose build writes down what its machine does.
struct Kernel {
    program: PathBuf,
    krate: PathBuf,
}

/// What's known of some environments, and which of them are left out: why.
type Asked = Result<(Sums, BTreeMap<u64, String>), String>;

/// Modules that slean's kernel checks here.
struct Modules {
    name: String,
    /// Where they and all their imports are, but for Lean's own.
    path: Vec<PathBuf>,
    /// What the check is told of them.
    args: Vec<String>,
    /// Those that bring all of their constants with them.
    names: Vec<String>,
}

impl Modules {
    /// The oracle's Mathlib.
    fn mathlib() -> Result<Modules, String> {
        let (commit, path) = crate::tcb::mathlib()?;
        Ok(Modules {
            name: format!("Mathlib at {commit}"),
            path: std::env::split_paths(&path).collect(),
            args: vec!["--roots=Mathlib".into()],
            names: vec!["Mathlib".into()],
        })
    }

    /// Those below `path`'s first directory, where stock Lean's Lake left them; their imports in the others.
    fn below(path: &[PathBuf]) -> Result<Modules, String> {
        let dir = path[0].canonicalize();
        let dir = dir.map_err(|e| format!("{}: {e}", path[0].display()))?;
        let mut files = Vec::new();
        crate::util::walk(&dir, &mut files);
        let name = |f: &PathBuf| {
            let own = f.strip_prefix(&dir).ok()?;
            let is = own.extension().is_some_and(|e| e == "olean");
            let parts = own.with_extension("");
            let parts = parts.iter().map(|p| p.to_str());
            let parts: Option<Vec<&str>> = parts.collect();
            is.then_some(parts?.join("."))
        };
        let mut names: Vec<String> = files.iter().filter_map(name).collect();
        names.sort();
        // (Lean's own programs each have a `main`: nothing can import two of them)
        let is_leans = names.iter().any(|n| n == "Init.Prelude");
        names.retain(|n| !is_leans || !LEANS_PROGRAMS.contains(&n.as_str()));
        if names.is_empty() {
            return Err(format!("no module in {}", dir.display()));
        }
        let all = names.join(",");
        Ok(Modules {
            name: dir.display().to_string(),
            path: path.to_vec(),
            args: vec![format!("--roots={all}"), format!("--modules={all}")],
            names,
        })
    }
}

/// Runs the command with stock Lean's toolchain `stock`, over Mathlib or over the modules in `path`'s first directory.
pub fn run(
    stock: &Path,
    jobs: Option<usize>,
    seed: Option<u64>,
    cases: Option<usize>,
    path: &[PathBuf],
) -> Result<(), String> {
    let t0 = Instant::now();
    slean_test_env::is_stock(stock)?;
    let root = crate::util::repo_root();
    let (first, count) = (seed.unwrap_or(1), cases.unwrap_or(CASES).max(1) as u64);
    let modules = match path {
        [] => Modules::mathlib()?,
        path => Modules::below(path)?,
    };
    let dir = root.join("target/decide-runs");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let built = Built::new(&root, stock, &dir)?;

    let tests = root.join("tests/decide-runs");
    let mut key = slean_oracle::hash::KeyBuilder::new("decide-runs");
    key.u64(first).u64(count);
    key.file(&tests.join("Rules.lean"))?;
    key.file(&tests.join("Vocab.lean"))?;
    key.file(&root.join("tests/kernel-fuzz/preludes.lean"))?;
    let mut said = Cases::new(key.finish());
    let mut is_wrong = |name: String, why: &str| {
        println!("{name}: {why}");
        said.wrong.insert(name);
    };
    let kernel = Kernel {
        program: crate::tcb::kernels_own_tests(&root)?,
        krate: root.join("engines/slean-kernel"),
    };
    if let Err(why) = built.questions(&kernel, &modules) {
        is_wrong(format!("the questions of {}", modules.name), &why);
    }
    let t0_ = Instant::now();
    // (a `lean` and a checker with little in them take less than a GiB)
    let at_once = jobs.unwrap_or_else(|| room::at_once(GIB, cpus().min(64)));
    let preludes = (first, count.div_ceil(TO_A_PRELUDE).max(4));
    let of_preludes = built.preludes(&root, &kernel, preludes, at_once)?;
    println!(
        "{} preludes that aren't Lean's: the machine and the proof say the same of {} questions over them and of {} over wrong imports; stock Lean's kernel, too, of the first ones; {} not right, {} left out ({:.0} s)",
        preludes.1,
        of_preludes.right,
        of_preludes.forged,
        of_preludes.wrong.len(),
        of_preludes.left_out.len(),
        t0_.elapsed().as_secs_f64()
    );
    for (i, why) in &of_preludes.wrong {
        is_wrong(format!("prelude {i}"), why);
    }
    // (one here and there; a generator that no longer runs would leave out all)
    if of_preludes.left_out.len() as u64 * 10 > preludes.1 {
        return Err(format!("nobody asks: {:?}", of_preludes.left_out));
    }
    let (exit, all) = built.asks(&["cases".into()], &dir.join("cases.log"))?;
    if exit != Exit::Code(0) {
        is_wrong("a condition's case".into(), &all);
    }
    // (any process can grow to its limit, and by a GiB more until somebody looks)
    let at_once = jobs.unwrap_or_else(|| room::at_once((MEMORY << 10) + GIB, cpus().min(48)));
    let (broken, _) = built.environments((first, LAWLESS), "lawless", at_once)?;
    if !broken.wrong.values().any(|l| l.starts_with("LAW ")) {
        is_wrong(
            "the laws over wrong imports".into(),
            "none is broken: nobody would see one that is",
        );
    }
    let (sums, left_out) = built.environments((first, count), "both", at_once)?;
    let named = |k: u64| format!("environment {k}");
    println!(
        "{} environments, half of them wrong: stock Lean's kernel denies something in {}; {} steps ({} without an answer), {} questions about the laws; {} environments left out, where it doesn't end",
        sums.environments,
        sums.wrong.len(),
        sums.steps,
        sums.unknown,
        sums.laws,
        left_out.len()
    );
    for (k, why) in sums.wrong.iter().take(SHOWN) {
        println!("  {}", why.chars().take(2000).collect::<String>());
        println!(
            "  (so once more: {} {k} 1 {TERMS} {STEPS} - both)",
            built.rules.display()
        );
    }
    said.wrong.extend(sums.wrong.into_keys().map(named));
    said.left_out
        .extend(left_out.into_iter().map(|(k, why)| (named(k), why)));
    let of_preludes = of_preludes.left_out.into_iter();
    said.left_out
        .extend(of_preludes.map(|(i, why)| (format!("prelude {i}"), why)));
    println!("{}", said.line());
    if !said.wrong.is_empty() {
        return Err(format!(
            "decide-runs: {} not right (--seed {first} --cases {count}; {} is kept)",
            said.wrong
                .iter()
                .take(SHOWN)
                .cloned()
                .collect::<Vec<_>>()
                .join(", "),
            dir.display()
        ));
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!("decide-runs: OK in {:.0} s", t0.elapsed().as_secs_f64());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR136: a step that stock Lean's kernel denies is wrong wherever it is, and so are a law that's broken over a right environment and an end
    /// that it doesn't have there. Over a wrong import such an end is none of ours: there it can end with an error over anything.
    #[test]
    fn what_stock_lean_denies_is_wrong() {
        let mut sums = Sums::default();
        let log = "at 7\nat 8\nNONE beta at 8 forged: a   ==>   b   (an error, then an error)\nat 9\n\
                   asked [delta 3, beta 5]; denied 0; no answer 1; ways to the end 4\nlaws [arg 7, step_op 2]; broken 0; silent 0, forged 1; by parts 0\n";
        assert_eq!(sums.add(log), Some(9));
        let right = Sums {
            environments: 3,
            steps: 8,
            laws: 9,
            unknown: 1,
            wrong: BTreeMap::new(),
        };
        assert_eq!(sums, right);
        for (line, wrong) in [
            ("RED beta at 7 right: x at 8 forged   ==>   y", Some(7)),
            ("RED the whole way at 8 forged: x", Some(8)),
            ("LAW type at 9: x", Some(9)),
            (
                "SILENT at 7 right: x   ==>   Bool.true   (Lean's: an error)",
                Some(7),
            ),
            (
                "SILENT at 8 forged, K by any steps: x right   ==>   Bool.true",
                None,
            ),
            ("at 10", None),
        ] {
            let mut sums = Sums::default();
            sums.add(line);
            assert_eq!(sums.wrong.keys().next().copied(), wrong, "{line}");
        }
        // (a process that was ended has no sums, and says where it was)
        assert_eq!(Sums::default().add("at 70\nat 71\n"), Some(71));
        assert_eq!(Sums::default().add("uncaught exception: no\n"), None);
    }

    /// spec 040 FR136: one question that isn't right turns the check red, whoever says so, and so does a check that asks none.
    #[test]
    fn a_question_that_is_not_right_is_wrong() {
        let of = |wrong: u64| {
            format!(
                "running 1 test\nnot right: question 3: no\n5 questions: 4 come to `true`, 0 to `false`, 1 back to the kernel; 9 steps, 3 in the longest; {wrong} not right\n"
            )
        };
        assert_eq!(followed(0, &of(0), true), Ok(5));
        assert!(followed(101, &of(0), true).is_err());
        let why = followed(0, &of(1), false).unwrap_err();
        assert!(
            why.contains("question 3: no") && why.contains("5 questions"),
            "{why}"
        );
        let none = of(0).replace("5 questions", "0 questions");
        for none in ["", "test result: ok.\n", &none] {
            assert!(followed(0, none, true).is_err(), "{none}");
        }
        assert_eq!(followed(0, &none, false), Ok(0));
        let why = followed(101, "rejected: A: module not found\n", true).unwrap_err();
        assert!(why.contains("module not found"), "{why}");
        let stock = |right, limit, no| {
            format!(
                "not right: question 3: it comes to x\n5 questions, {right} right by official Lean, {limit} at a limit, {no} not right\n"
            )
        };
        assert_eq!(right_by_stock(&stock(5, 0, 0)), Ok(5));
        assert!(
            right_by_stock(&stock(4, 0, 1))
                .unwrap_err()
                .contains("it comes to x")
        );
        assert!(right_by_stock(&stock(4, 1, 0)).is_err());
        assert!(right_by_stock("uncaught exception: unknown module\n").is_err());
    }
}
