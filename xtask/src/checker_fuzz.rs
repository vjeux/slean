//! spec 040 FR134: random groups of modules that no kernel has seen, for `leanchecker` (`cargo xtask oracle checker-fuzz`). A Lean file makes them
//! (`tests/checker-fuzz/groups.lean`), a group from its number alone: a few names in several modules that name each other, now and then in a circle.
//! Stock Lean's `leanchecker` and slean's are asked the same of each group: its modules in several orders, some of them, and each by itself, with
//! `--fresh` too. A yes that slean's alone gives is a proof of `False` that somebody could hand in.
//!
//! slean reads modules in three forms, each by code of its own: Lean's files, a pack for each module as `lake build` leaves it, and one pack for a
//! package as the CDN has it. Stock Lean is asked about its files, and slean about each question in one of the three, by turns.

use rayon::prelude::*;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use slean_oracle::asked::Cases;
use slean_oracle::toolchain::users_command;

/// How many groups a run makes when it is not told.
const CASES: usize = 200;
/// The groups that one `lean` writes.
const CHUNK: u64 = 10;
/// Past it a checker that has not answered is taken to never answer.
const LIMIT: Duration = Duration::from_secs(120);
/// How many questions that are answered otherwise are shown.
const SHOWN: usize = 10;

/// What's asked of `leanchecker`: a line of a group's `.ask`.
struct Question {
    group: String,
    args: Vec<String>,
    /// One of the modules, or an import of theirs, has an unsafe or partial constant.
    is_unsafe: bool,
}

impl Question {
    /// `line` of what's asked of `group`: the arguments, and behind a tab whether they're `unsafe`.
    fn of(group: &str, line: &str) -> Result<Question, String> {
        let (args, mark) = line
            .split_once('\t')
            .ok_or_else(|| format!("{group}: no question: {line}"))?;
        Ok(Question {
            group: group.into(),
            args: args.split_whitespace().map(str::to_string).collect(),
            is_unsafe: mark == "unsafe",
        })
    }

    fn name(&self) -> String {
        self.args.join(" ")
    }
}

/// How slean finds a group's modules.
#[derive(Clone, Copy, Debug)]
enum Form {
    /// Stock Lean's own files.
    Files,
    /// A pack for each.
    Packs,
    /// All of them in one, as an install from the CDN leaves a package.
    Package,
}

impl Form {
    /// That of the question with this number.
    fn of(number: usize) -> Form {
        [Form::Files, Form::Packs, Form::Package][number % 3]
    }

    /// Where the modules of `group` lie so, below `dir`.
    fn path(self, dir: &Path, group: &str) -> PathBuf {
        match self {
            Form::Files => dir.to_path_buf(),
            Form::Packs => dir.join("packs"),
            Form::Package => build_of(dir, group).join("lib/lean"),
        }
    }
}

/// The build directory of the package `group`, below `dir`.
fn build_of(dir: &Path, group: &str) -> PathBuf {
    dir.join("packages").join(group).join(".lake/build")
}

/// How a checker ends.
#[derive(Clone, Debug, PartialEq)]
enum Answer {
    Yes,
    /// Its words.
    No(String),
    /// It crashed, or didn't end in time: why.
    None(String),
}

impl Answer {
    fn of(code: Option<i32>, said: &str) -> Answer {
        let said = said.trim().lines().take(3).collect::<Vec<_>>().join(" / ");
        match code {
            Some(0) => Answer::Yes,
            // (a signal's number and 128, as a shell has it, and a panic of Rust's)
            Some(code) if code < 128 && code != 101 => Answer::No(said),
            Some(code) => Answer::None(format!("exit {code}: {said}")),
            None => Answer::None(format!("a signal: {said}")),
        }
    }
}

/// What's to be said of slean's answer beside stock Lean's.
#[derive(Debug, PartialEq)]
enum Verdict {
    Right,
    /// Another one, and it's known why.
    Known(&'static str),
    /// Stock Lean has none.
    LeftOut(String),
    Wrong(String),
}

/// What an import says of two modules that declare one name.
const TWICE: &str = " failed, environment already contains '";

fn verdict(q: &Question, stock: &Answer, slean: &Answer) -> Verdict {
    match (stock, slean) {
        (_, Answer::None(why)) => Verdict::Wrong(format!("slean's has no answer ({why})")),
        (Answer::None(why), _) => Verdict::LeftOut(format!("stock Lean's has no answer ({why})")),
        (Answer::Yes, Answer::Yes) | (Answer::No(_), Answer::No(_)) => Verdict::Right,
        (Answer::No(why), Answer::Yes) => {
            Verdict::Wrong(format!("slean's accepts what stock Lean's refuses ({why})"))
        }
        // (it's right to refuse them: no such module can be compiled)
        (Answer::Yes, Answer::No(why)) if q.is_unsafe && why.contains("reference cycle") => {
            Verdict::Known("unsafe constants in a circle, which stock Lean's passes over")
        }
        // (stock Lean 4.37 passes over two modules that one of the imports compared when it was compiled; a module that nobody compiled has compared nothing)
        (Answer::Yes, Answer::No(why)) if why.contains(TWICE) => Verdict::Known(
            "a name in two modules, one of which was made by hand (DIFFERENCES.md, \"All modules of an import are compared, each time\")",
        ),
        (Answer::Yes, Answer::No(why)) => {
            Verdict::Wrong(format!("slean's refuses what stock Lean's accepts ({why})"))
        }
    }
}

/// `program` of the toolchain that has `lean`, its own `bin` first in `PATH`: stock Lean's `leanchecker` runs the `lean` that it finds there.
fn beside(lean: &Path, program: &str) -> Command {
    let mut cmd = users_command(&lean.with_file_name(program));
    let bin = lean.parent().map(Path::to_path_buf);
    let rest = std::env::var_os("PATH").unwrap_or_default();
    let dirs = bin.into_iter().chain(std::env::split_paths(&rest));
    cmd.env("PATH", std::env::join_paths(dirs).unwrap_or_default());
    cmd
}

/// The groups from `first` on, `count` of them, in `dir`, and what's asked of them.
fn write(
    stock: &Path,
    file: &Path,
    dir: &Path,
    first: u64,
    count: u64,
) -> Result<Vec<Question>, String> {
    let mut cmd = beside(stock, "lean");
    cmd.arg("--run").arg(file).arg(dir);
    cmd.args([first.to_string(), count.to_string()]);
    let out = crate::ide_smoke::output_within(cmd, LIMIT)?;
    if !out.status.success() {
        let said = String::from_utf8_lossy(&out.stderr);
        return Err(format!("groups {first} on: {}: {said}", out.status));
    }
    let mut all = Vec::new();
    for k in first..first + count {
        pack(dir, &format!("G{k}"))?;
        let asks = dir.join(format!("G{k}.ask"));
        let text =
            std::fs::read_to_string(&asks).map_err(|e| format!("{}: {e}", asks.display()))?;
        let mut its: Vec<&str> = text.lines().collect();
        its.sort_unstable();
        its.dedup();
        for line in its {
            all.push(Question::of(&format!("G{k}"), line)?);
        }
    }
    Ok(all)
}

/// The modules of `group`, which stock Lean wrote to `dir`, in slean's other two forms ([`Form`]).
fn pack(dir: &Path, group: &str) -> Result<(), String> {
    let at = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let build = build_of(dir, group);
    let [packs, lib] = [Form::Packs, Form::Package].map(|form| form.path(dir, group));
    for d in [&packs, &lib] {
        std::fs::create_dir_all(d).map_err(|e| at(d, e))?;
    }
    for m in 0.. {
        let name = format!("{group}M{m}");
        let olean = dir.join(format!("{name}.olean"));
        if !olean.exists() {
            break;
        }
        let (pack, _) = crate::pack::convert_one(dir, &olean, false)?;
        for d in [&packs, &lib] {
            let to = d.join(format!("{name}.slean"));
            std::fs::write(&to, &pack).map_err(|e| at(&to, e))?;
        }
    }
    crate::pack_package::gather(&build, group)
}

pub fn run(
    slean_arg: Option<&Path>,
    stock_arg: Option<&Path>,
    allow_other_reference: bool,
    jobs: Option<usize>,
    seed: Option<u64>,
    cases: Option<usize>,
) -> Result<(), String> {
    let t0 = Instant::now();
    let (slean, stock, _) =
        crate::soundness_corpus::resolve_pair(slean_arg, stock_arg, allow_other_reference)?;
    let first = seed.unwrap_or(1);
    let count = cases.unwrap_or(CASES).max(1) as u64;
    let root = crate::util::repo_root();
    let file = root.join("tests/checker-fuzz/groups.lean");
    let dir: PathBuf = root.join("target/checker-fuzz");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;

    let room = || slean_oracle::room::at_once(512 * slean_oracle::room::MIB, 32);
    let jobs = jobs.unwrap_or_else(room);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;
    let written: Vec<Result<Vec<Question>, String>> = pool.install(|| {
        (0..count.div_ceil(CHUNK))
            .into_par_iter()
            .map(|k| {
                let at = first + k * CHUNK;
                write(&stock.lean, &file, &dir, at, CHUNK.min(first + count - at))
            })
            .collect()
    });
    let mut questions = Vec::new();
    for its in written {
        questions.extend(its?);
    }
    println!(
        "checker-fuzz: {} questions about {count} groups, {jobs} at once",
        questions.len()
    );
    let ask = |lean: &Path, q: &Question, form: Form| {
        let mut cmd = beside(lean, "leanchecker");
        cmd.args(&q.args)
            .env("LEAN_PATH", form.path(&dir, &q.group));
        match crate::ide_smoke::output_within(cmd, LIMIT) {
            Ok(o) => {
                let said = [o.stdout, o.stderr].concat();
                Answer::of(o.status.code(), &String::from_utf8_lossy(&said))
            }
            Err(e) => Answer::None(e),
        }
    };
    let found: Vec<(Answer, Verdict)> = pool.install(|| {
        questions
            .par_iter()
            .enumerate()
            .map(|(i, q)| {
                // (now and then stock Lean's ends by a signal, and gives the same question an answer the next time)
                let a = match ask(&stock.lean, q, Form::Files) {
                    Answer::None(_) => ask(&stock.lean, q, Form::Files),
                    a => a,
                };
                let b = ask(&slean.lean, q, Form::of(i));
                let verdict = verdict(q, &a, &b);
                (a, verdict)
            })
            .collect()
    });

    let mut key = slean_oracle::hash::KeyBuilder::new("checker-fuzz");
    key.u64(first).u64(count).file(&file)?;
    let mut said = Cases::new(key.finish());
    let accepted = found.iter().filter(|(a, _)| *a == Answer::Yes).count();
    let mut known = std::collections::BTreeMap::<&str, usize>::new();
    for (i, (q, (_, verdict))) in questions.iter().zip(&found).enumerate() {
        match verdict {
            Verdict::Right => {}
            Verdict::Known(why) => *known.entry(why).or_default() += 1,
            Verdict::LeftOut(why) => {
                said.left_out.insert(q.name(), why.clone());
            }
            Verdict::Wrong(why) => {
                if said.wrong.len() < SHOWN {
                    println!("{}: {why}", q.name());
                    println!(
                        "  what's in them: {}; as slean had them: LEAN_PATH={} leanchecker {}",
                        dir.join(format!("{}.txt", q.group)).display(),
                        Form::of(i).path(&dir, &q.group).display(),
                        q.name()
                    );
                }
                said.wrong.insert(q.name());
            }
        }
    }
    println!(
        "{count} groups, {} questions: stock Lean's says yes to {accepted}, {} are answered otherwise, {} left out",
        questions.len(),
        said.wrong.len(),
        said.left_out.len()
    );
    for (why, n) in &known {
        println!("known: {n} times slean's refuses what stock Lean's accepts: {why}");
    }
    println!("{}", said.line());
    let asked = questions.len();
    // A generator whose groups are all refused, or all accepted, would find little.
    if asked >= 100 && (accepted < asked / 20 || accepted > asked - asked / 5) {
        return Err("checker-fuzz: stock Lean's gave nearly every question one answer".into());
    }
    if !said.wrong.is_empty() {
        return Err(format!(
            "checker-fuzz: {} answers are not right (--seed {first} --cases {count})",
            said.wrong.len()
        ));
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!(
        "checker-fuzz: OK, groups {first} to {} in {:.1} s",
        first + count - 1,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR134: what's asked is read with what a refusal may rest on.
    #[test]
    fn a_question_is_read_with_its_mark() {
        let q = Question::of("G7", "--fresh G7M1\tunsafe").unwrap();
        assert_eq!(q.args, ["--fresh", "G7M1"]);
        assert!(q.is_unsafe);
        let q = Question::of("G7", "G7M1 G7M0\t").unwrap();
        assert!(!q.is_unsafe);
        assert!(Question::of("G7", "G7M1 G7M0").is_err());
    }

    /// spec 040 FR134: a yes that stock Lean doesn't give is wrong whatever the modules have, and so is an end without an answer; a no where stock
    /// Lean says yes is wrong, too, but for the one that's known, where it can come of what's known.
    #[test]
    fn a_yes_that_only_slean_gives_is_wrong() {
        let no = |why: &str| Answer::No(why.into());
        let circle = no("corrupt olean: reference cycle through r");
        let none = Answer::of(Some(134), "");
        let is_wrong = |v: Verdict| matches!(v, Verdict::Wrong(_));
        for line in ["G7M1\t", "--fresh G7M1\tunsafe"] {
            let q = Question::of("G7", line).unwrap();
            let asked = |stock: &Answer, slean: &Answer| verdict(&q, stock, slean);
            assert!(is_wrong(asked(&circle, &Answer::Yes)));
            assert!(is_wrong(asked(&Answer::Yes, &none)));
            assert!(is_wrong(asked(&circle, &none)));
            assert!(matches!(asked(&none, &Answer::Yes), Verdict::LeftOut(_)));
            assert_eq!(asked(&no("a"), &no("b")), Verdict::Right);
            assert_eq!(asked(&Answer::Yes, &Answer::Yes), Verdict::Right);
            assert!(is_wrong(asked(&Answer::Yes, &no("p"))));
            let known = matches!(asked(&Answer::Yes, &circle), Verdict::Known(_));
            assert_eq!(known, q.is_unsafe);
            // a name that two modules have, which slean compares at each import
            let twice = no("import G7M1 failed, environment already contains 'v' from G7M0");
            assert!(matches!(asked(&Answer::Yes, &twice), Verdict::Known(_)));
            assert!(is_wrong(asked(&twice, &Answer::Yes)));
        }
    }

    /// spec 040 FR134: a crash is no refusal.
    #[test]
    fn a_crash_is_no_answer() {
        assert_eq!(Answer::of(Some(0), "said"), Answer::Yes);
        assert_eq!(Answer::of(Some(1), " no\n"), Answer::No("no".into()));
        for code in [Some(139), Some(101), None] {
            assert!(matches!(Answer::of(code, ""), Answer::None(_)));
        }
    }
}
