//! spec 040 FR134: random groups of modules that no kernel has seen, for `leanchecker` (`cargo xtask oracle checker-fuzz`). A Lean file makes them
//! (`tests/checker-fuzz/groups.lean`), a group from its number alone: a few names in several modules that name each other, now and then in a circle.
//! Stock Lean's `leanchecker` and slean's are asked the same of each group: its modules in several orders, some of them, and each by itself, with
//! `--fresh` too. A yes that slean's alone gives is a proof of `False` that somebody could hand in.
//!
//! Beside them each run asks about theorems over an import that's wrong in one place, by a list (`tests/checker-fuzz/over_imports.lean`): the theorem's
//! module alone, and a file of `lean`'s over it.
//!
//! slean reads modules in three forms, each by code of its own: Lean's files, a pack for each module as `lake build` leaves it, and one pack for a
//! package as the CDN has it. Stock Lean is asked about its files, and slean about each question in one of the three, by turns; about those of the list
//! in all three.

use rayon::prelude::*;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use slean_oracle::asked::Cases;
use slean_oracle::process::{self, Exit, Spec};
use slean_oracle::toolchain::users_command;

/// How many groups a run makes when it is not told.
const CASES: usize = 200;
/// The groups that one `lean` writes.
const CHUNK: u64 = 10;
/// Past it a checker that has not answered is taken to never answer.
const LIMIT: Duration = Duration::from_secs(120);
/// And one that is asked, past this much memory (KiB): modules that nobody has checked can make a checker grow until the machine has no more (Dec 28).
/// It decides about no answer that there is: a question that has one takes half a GiB at most. (Who writes the modules may have what the oracle gives
/// any program.)
const MEMORY: u64 = 2 << 20;
/// How many questions that are answered otherwise are shown.
const SHOWN: usize = 10;

/// What's asked of `leanchecker`, or of `lean` if that's the first word: a line of a group's `.ask`.
#[derive(Clone)]
struct Question {
    group: String,
    args: Vec<String>,
    has: Vec<Has>,
}

/// What the modules of a question, or an import of theirs, have, of which slean's checker may refuse something that stock Lean's accepts.
#[derive(Clone, Debug, PartialEq)]
enum Has {
    /// An unsafe or partial constant.
    Unsafe,
    /// Something that slean's checker alone looks at (DIFFERENCES.md): a field of an inductive type that stock Lean's works out for itself and
    /// doesn't compare, a constant of `Quot`'s, one name twice.
    More,
    /// A `String` of their own.
    String,
    /// A constant that names one which its module doesn't see.
    Missing,
    /// Constants of a module that name one another.
    Circle,
    /// A theorem of this name that several modules have.
    Copy(String),
}

impl Question {
    /// `line` of what's asked of `group`: the arguments, and behind a tab what they have ([`Has`]).
    fn of(group: &str, line: &str) -> Result<Question, String> {
        let (args, mark) = line
            .split_once('\t')
            .ok_or_else(|| format!("{group}: no question: {line}"))?;
        Ok(Question {
            group: group.into(),
            args: args.split_whitespace().map(str::to_string).collect(),
            has: mark
                .split_whitespace()
                .map(|word| match word {
                    "unsafe" => Ok(Has::Unsafe),
                    "more" => Ok(Has::More),
                    "string" => Ok(Has::String),
                    "missing" => Ok(Has::Missing),
                    "circle" => Ok(Has::Circle),
                    _ => match word.strip_prefix("copy=") {
                        Some(name) => Ok(Has::Copy(name.into())),
                        None => Err(format!("{group}: nobody knows `{word}`")),
                    },
                })
                .collect::<Result<_, _>>()?,
        })
    }

    /// Why slean's checker refuses with the words `why` what stock Lean's accepts, if that's known ([`Has::known`]).
    fn known(&self, why: &str) -> Option<&'static str> {
        let has_a_copy = self.has.iter().any(|has| matches!(has, Has::Copy(_)));
        // (its replay doesn't come to a constant that rests on itself, where an import has another one of its name)
        if has_a_copy && self.has.contains(&Has::Circle) && why.contains("reference cycle") {
            return Some("constants in a circle, one of which another module has, too");
        }
        self.has.iter().find_map(|has| has.known(why))
    }

    fn name(&self) -> String {
        self.args.join(" ")
    }

    /// The program that's asked, and with what.
    fn command(&self) -> (&str, &[String]) {
        match self.args.split_first() {
            Some((lean, file)) if lean == "lean" => ("lean", file),
            _ => ("leanchecker", &self.args),
        }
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
    const ALL: [Form; 3] = [Form::Files, Form::Packs, Form::Package];

    /// That of the question with this number.
    fn of(number: usize) -> Form {
        Form::ALL[number % 3]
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
    /// It crashed: how.
    None(String),
    /// It had none by the end of its time or of its memory: which.
    Late(String),
}

impl Answer {
    /// That of a program that ended so.
    fn at(exit: &Exit, said: &str) -> Answer {
        match exit.limit() {
            true => Answer::Late(exit.to_string()),
            false => Answer::of(exit.code(), said),
        }
    }

    fn of(code: Option<i32>, said: &str) -> Answer {
        let panics = said.lines().any(|l| l.starts_with("PANIC at "));
        let said = said.trim().lines().take(3).collect::<Vec<_>>().join(" / ");
        match code {
            // (compiled Lean goes on after its own panic, with some value: a yes that comes of it is none)
            Some(0) if panics => Answer::None(format!("a panic of Lean's: {said}")),
            Some(0) => Answer::Yes,
            // (a signal's number and 128, as a shell has it, and a panic of Rust's)
            Some(code) if code < 128 && code != 101 => Answer::No(said),
            Some(code) => Answer::None(format!("exit {code}: {said}")),
            None => Answer::None(format!("a signal: {said}")),
        }
    }
}

impl Has {
    /// Why slean's checker refuses with the words `why` what stock Lean's accepts, if that's known: each reason with slean's own words for it, so that
    /// another refusal of the same modules is wrong.
    fn known(&self, why: &str) -> Option<&'static str> {
        const TEXT: &str = "a string literal stands for `String.ofList [Char.ofNat c, …]`";
        const OF_LISTS: &str = "what it says of its constants goes by ";
        // (DIFFERENCES.md, "Module files that Lean did not write")
        const MORE: [&str; 8] = [
            "No such quotient constant ",
            // (an import has one of its name, which says something else)
            "Invalid quotient constant ",
            // (official Lean's adds the whole package where it meets one of its four constants; slean's wants those that the constant's type names)
            "before the quotient package's 'Quot'",
            "before the quotient package's 'Quot.mk'",
            "Invalid inductive type ",
            "is missing from its inductive type",
            "is listed twice",
            // (the same where the file has a tree of its names, as since Lean 4.37: that has one of the two)
            "is another in the tree of the module's names",
        ];
        match self {
            // (it's right to refuse them: no such module can be compiled)
            Has::Unsafe if why.contains("reference cycle") => {
                Some("unsafe constants in a circle, which stock Lean's passes over")
            }
            Has::More if MORE.iter().any(|m| why.contains(m)) => {
                Some("what stock Lean's doesn't compare with what its kernel makes")
            }
            // (stock Lean's goes by the names, and one that isn't there needn't matter: a `String.ofList` that forgets the characters)
            Has::String if why.contains(TEXT) => {
                Some("a text whose `String.ofList` or `Char.ofNat` isn't there")
            }
            // (DIFFERENCES.md, "`leanchecker` checks what a module says of its constants". With `--fresh` stock Lean's goes by the last copy of a theorem, and so by none that is like that.)
            Has::Missing if why.contains(OF_LISTS) && why.contains(", and it doesn't see that") => {
                Some("a list of axioms that goes by a constant which isn't there")
            }
            Has::Circle if why.contains(OF_LISTS) && why.contains("rest on one another") => {
                Some("a list of axioms that goes by constants in a circle")
            }
            Has::Copy(p) if why.contains(&format!("it has a proof of {p} of its own, which another module has, too, and that proof can't be checked")) => {
                Some("a theorem that another module has, too, by a proof of which nobody can say whether it's right")
            }
            // (its replay passes over a theorem that an import has, and with `--fresh` over each but the last one)
            Has::Copy(p) if why.contains(&format!("while checking declaration '{p}': ")) && why.contains("(kernel) ") => {
                Some("a wrong proof of a theorem that another module has, too")
            }
            _ => None,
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
        // (a definition that unfolds to itself, which neither can give up)
        (Answer::Late(why), Answer::Late(_)) => Verdict::LeftOut(format!("neither ends ({why})")),
        (_, Answer::None(why) | Answer::Late(why)) => {
            Verdict::Wrong(format!("slean's has no answer ({why})"))
        }
        (Answer::None(why) | Answer::Late(why), slean) => Verdict::LeftOut(format!(
            "stock Lean's has no answer ({why}), slean's {}",
            match slean {
                Answer::Yes => "says yes".into(),
                Answer::No(words) => format!("refuses it ({words})"),
                Answer::None(_) | Answer::Late(_) => "has none".to_string(),
            }
        )),
        (Answer::Yes, Answer::Yes) | (Answer::No(_), Answer::No(_)) => Verdict::Right,
        (Answer::No(why), Answer::Yes) => {
            Verdict::Wrong(format!("slean's accepts what stock Lean's refuses ({why})"))
        }
        (Answer::Yes, Answer::No(why)) if let Some(known) = q.known(why) => Verdict::Known(known),
        // (stock Lean 4.37 passes over two modules that one of the imports compared when it was compiled; a module that nobody compiled has compared nothing)
        (Answer::Yes, Answer::No(why)) if why.contains(TWICE) => Verdict::Known(
            "a name in two modules, one of which was made by hand (DIFFERENCES.md, \"All modules of an import are compared, each time\")",
        ),
        (Answer::Yes, Answer::No(why)) => {
            Verdict::Wrong(format!("slean's refuses what stock Lean's accepts ({why})"))
        }
    }
}

/// `program` of the toolchain that has `lean`, its own `bin` first in `PATH`: stock Lean's `leanchecker` runs the `lean` that it finds there. It has
/// [`LIMIT`], and all that it started ends with it.
fn beside(lean: &Path, program: &str, dir: &Path) -> Spec {
    let cmd = users_command(lean.with_file_name(program));
    let mut spec = Spec::new(cmd.get_program(), dir).timeout(LIMIT);
    spec.env = cmd
        .get_envs()
        .map(|(k, v)| (k.into(), v.map(Into::into)))
        .collect();
    let bin = lean.parent().map(Path::to_path_buf);
    let rest = std::env::var_os("PATH").unwrap_or_default();
    let dirs = bin.into_iter().chain(std::env::split_paths(&rest));
    spec.env("PATH", std::env::join_paths(dirs).unwrap_or_default())
}

/// How `spec` ends, and what it says, which goes through the file `log`.
fn end_of(spec: &Spec, log: &Path) -> Result<(Exit, String), String> {
    let exit = process::run(spec, log)?.exit;
    let said = std::fs::read(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let _ = std::fs::remove_file(log);
    Ok((exit, String::from_utf8_lossy(&said).into_owned()))
}

/// Has stock Lean write modules to `dir`, by the program `file` with `args`.
fn write(stock: &Path, file: &Path, dir: &Path, args: &[u64]) -> Result<(), String> {
    let spec = beside(stock, "lean", dir).arg("--run").arg(file).arg(dir);
    let spec = spec.args(args.iter().map(u64::to_string));
    let first = args.first().copied().unwrap_or_default();
    let stem = file.file_stem().unwrap_or_default().display();
    let (exit, said) = end_of(&spec, &dir.join(format!("{stem}-{first}.log")))?;
    match exit {
        Exit::Code(0) => Ok(()),
        _ => Err(format!("{} {args:?}: {exit}: {said}", file.display())),
    }
}

/// What's asked of `group`, whose modules stock Lean wrote to `dir`; they're put into slean's other two forms.
fn asked(dir: &Path, group: &str) -> Result<Vec<Question>, String> {
    pack(dir, group)?;
    let asks = dir.join(format!("{group}.ask"));
    let text = std::fs::read_to_string(&asks).map_err(|e| format!("{}: {e}", asks.display()))?;
    let mut its: Vec<&str> = text.lines().collect();
    its.sort_unstable();
    its.dedup();
    its.into_iter()
        .map(|line| Question::of(group, line))
        .collect()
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
    let [groups, over_imports] =
        ["groups", "over_imports"].map(|f| root.join(format!("tests/checker-fuzz/{f}.lean")));
    let dir: PathBuf = root.join("target/checker-fuzz");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;

    // (any of them can grow to its limit, and by a GiB more until somebody looks: that's twice a second)
    let room = || slean_oracle::room::at_once((MEMORY << 10) + slean_oracle::room::GIB, 32);
    let jobs = jobs.unwrap_or_else(room);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;
    let chunk = |k: u64| -> Result<Vec<Question>, String> {
        let at = first + k * CHUNK;
        let n = CHUNK.min(first + count - at);
        write(&stock.lean, &groups, &dir, &[at, n])?;
        let its: Result<Vec<_>, _> = (at..at + n)
            .map(|k| asked(&dir, &format!("G{k}")))
            .collect();
        Ok(its?.into_iter().flatten().collect())
    };
    let list = || -> Result<Vec<Question>, String> {
        write(&stock.lean, &over_imports, &dir, &[])?;
        let its = (0..).map(|k| format!("W{k}"));
        let its = its.take_while(|w| dir.join(format!("{w}.ask")).exists());
        let its: Result<Vec<_>, _> = its.map(|w| asked(&dir, &w)).collect();
        Ok(its?.into_iter().flatten().collect())
    };
    let (written, over): (Vec<_>, _) = pool.install(|| {
        let chunks = || {
            let chunks = (0..count.div_ceil(CHUNK)).into_par_iter().map(chunk);
            chunks.collect()
        };
        rayon::join(chunks, list)
    });
    let mut questions = Vec::new();
    for its in written {
        questions.extend(its?);
    }
    let random = questions.len();
    // Each with the forms in which slean is asked: stock Lean is asked once.
    let mut questions: Vec<(Question, Vec<Form>)> = (questions.into_iter().enumerate())
        .map(|(i, q)| (q, vec![Form::of(i)]))
        .collect();
    questions.extend(over?.into_iter().map(|q| (q, Form::ALL.to_vec())));
    let all: usize = questions.iter().map(|(_, forms)| forms.len()).sum();
    println!(
        "checker-fuzz: {random} questions about {count} groups, {} over an import that's wrong, {jobs} at once",
        all - random
    );
    let ask = |lean: &Path,
               (number, q): (usize, &Question),
               form: Form,
               who: &str|
     -> Result<Answer, String> {
        let (program, args) = q.command();
        let spec = beside(lean, program, &dir).args(args);
        let mut spec = spec.env("LEAN_PATH", form.path(&dir, &q.group));
        spec.max_rss_kb = MEMORY;
        let (exit, said) = end_of(&spec, &dir.join(format!("{number}-{who}-{form:?}.log")))?;
        Ok(Answer::at(&exit, &said))
    };
    let found: Result<Vec<(Answer, Vec<Verdict>)>, String> = pool.install(|| {
        let its = questions.par_iter().enumerate();
        its.map(|(i, (q, forms))| {
            // (now and then stock Lean's ends by a signal, and gives the same question an answer the next time)
            let a = match ask(&stock.lean, (i, q), Form::Files, "stock")? {
                Answer::None(_) => ask(&stock.lean, (i, q), Form::Files, "stock")?,
                a => a,
            };
            let each = |form: &Form| {
                let b = ask(&slean.lean, (i, q), *form, "slean")?;
                Ok(verdict(q, &a, &b))
            };
            let verdicts: Result<Vec<_>, String> = forms.iter().map(each).collect();
            Ok((a, verdicts?))
        })
        .collect()
    });
    let found = found?;

    let mut key = slean_oracle::hash::KeyBuilder::new("checker-fuzz");
    key.u64(first).u64(count);
    key.file(&groups)?.file(&over_imports)?;
    let mut said = Cases::new(key.finish());
    let is_yes = |(a, _): &&(Answer, Vec<Verdict>)| *a == Answer::Yes;
    let accepted: usize = found.iter().filter(is_yes).map(|(_, v)| v.len()).sum();
    let mut known = std::collections::BTreeMap::<&str, usize>::new();
    let each = questions
        .iter()
        .zip(&found)
        .flat_map(|((q, forms), (_, v))| {
            let each = forms.iter().zip(v);
            each.map(move |(form, verdict)| (q, form, verdict))
        });
    for (q, form, verdict) in each {
        let name = format!("{} ({form:?})", q.name());
        match verdict {
            Verdict::Right => {}
            Verdict::Known(why) => *known.entry(why).or_default() += 1,
            Verdict::LeftOut(why) => {
                println!("left out: {name}: {why}");
                said.left_out.insert(name, why.clone());
            }
            Verdict::Wrong(why) => {
                if said.wrong.len() < SHOWN {
                    let (program, args) = q.command();
                    println!("{name}: {why}");
                    println!(
                        "  what's in them: {}; as slean had them: LEAN_PATH={} {program} {}",
                        dir.join(format!("{}.txt", q.group)).display(),
                        form.path(&dir, &q.group).display(),
                        args.join(" ")
                    );
                }
                said.wrong.insert(name);
            }
        }
    }
    println!(
        "{count} groups, {} questions: stock Lean's says yes to {accepted}, {} are answered otherwise, {} left out",
        all,
        said.wrong.len(),
        said.left_out.len()
    );
    for (why, n) in &known {
        println!("known: {n} times slean's refuses what stock Lean's accepts: {why}");
    }
    println!("{}", said.line());
    // A generator whose groups are all refused, or all accepted, would find little.
    let yes = found.iter().take(random).filter(is_yes).count();
    if random >= 100 && (yes < random / 20 || yes > random - random / 5) {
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
        assert_eq!(q.has, [Has::Unsafe]);
        let has = |line| Question::of("G7", line).map(|q| q.has);
        assert_eq!(has("G7M1 G7M0\t"), Ok(vec![]));
        assert_eq!(has("G7M1\tmore"), Ok(vec![Has::More]));
        assert_eq!(has("G7M1\tstring"), Ok(vec![Has::String]));
        assert_eq!(
            has("G7M1\tmissing circle copy=p"),
            Ok(vec![Has::Missing, Has::Circle, Has::Copy("p".into())])
        );
        let of = |line| Question::of("W7", line).unwrap();
        assert_eq!(
            of("lean W7.lean\t").command(),
            ("lean", &["W7.lean".to_string()][..])
        );
        assert_eq!(
            of("W7M1\t").command(),
            ("leanchecker", &["W7M1".to_string()][..])
        );
        assert!(has("G7M1 G7M0").is_err() && has("G7M1\tcopy=p less").is_err());
        assert!(has("G7M1\tcopy").is_err());
    }

    /// spec 040 FR134: a yes that stock Lean doesn't give is wrong whatever the modules have, and so is an end without an answer; a no where stock
    /// Lean says yes is wrong, too, but for the one that's known, where it can come of what's known.
    #[test]
    fn a_yes_that_only_slean_gives_is_wrong() {
        let no = |why: &str| Answer::No(why.into());
        let circle = no("corrupt olean: reference cycle through r");
        let text = no("a string literal stands for `String.ofList [Char.ofNat c, …]` only when");
        let none = Answer::of(Some(134), "");
        let late = Answer::Late("over 120 s".into());
        let is_wrong = |v: Verdict| matches!(v, Verdict::Wrong(_));
        for line in [
            "G7M1\t",
            "--fresh G7M1\tunsafe",
            "G7M1\tmore",
            "G7M1\tstring",
            "G7M1\tmissing",
            "G7M1\tcircle",
            "G7M1\tcopy=p",
            "G7M1\tcopy=q",
            "G7M1\tcopy=q copy=p more",
        ] {
            let q = Question::of("G7", line).unwrap();
            let asked = |stock: &Answer, slean: &Answer| verdict(&q, stock, slean);
            assert!(is_wrong(asked(&circle, &Answer::Yes)));
            assert!(is_wrong(asked(&Answer::Yes, &none)));
            assert!(is_wrong(asked(&circle, &none)));
            assert!(matches!(asked(&none, &Answer::Yes), Verdict::LeftOut(_)));
            // (where neither ends nobody says something wrong, and a crash is wrong beside whatever)
            assert!(matches!(asked(&late, &late), Verdict::LeftOut(_)));
            assert!(matches!(asked(&late, &Answer::Yes), Verdict::LeftOut(_)));
            assert!(is_wrong(asked(&Answer::Yes, &late)) && is_wrong(asked(&circle, &late)));
            assert!(is_wrong(asked(&late, &none)));
            assert_eq!(asked(&no("a"), &no("b")), Verdict::Right);
            assert_eq!(asked(&Answer::Yes, &Answer::Yes), Verdict::Right);
            let known = |why| matches!(asked(&Answer::Yes, why), Verdict::Known(_));
            // (whatever a group has, a refusal for another reason is wrong)
            let more = no("No such quotient constant Quot.mk");
            let another = no("unknown constant 'p'");
            assert!(!known(&another));
            let list = |by: &str| no(&format!("what it says of its constants goes by {by}"));
            let [missing, round] = [
                "p, which rests on q, and it doesn't see that",
                "some that rest on one another, and p rests on these",
            ]
            .map(list);
            let unsaid = no(
                "it has a proof of p of its own, which another module has, too, and that proof can't be checked",
            );
            let wrong_copy = no(
                "leanchecker found a problem in G7M1 / uncaught exception: while checking declaration 'p': / (kernel) declaration type mismatch, 'p' has type",
            );
            for (why, of) in [
                (&circle, Has::Unsafe),
                (&more, Has::More),
                (&text, Has::String),
                (&missing, Has::Missing),
                (&round, Has::Circle),
                (&unsaid, Has::Copy("p".into())),
                (&wrong_copy, Has::Copy("p".into())),
            ] {
                assert_eq!(known(why), q.has.contains(&of), "{line}: {why:?}");
            }
            // A constant that says it's one of `Quot`'s and isn't what the kernel has by that name: nothing of that kind, or another one of them, which an import has. (Jan 1, 2027: the
            // second was missing here, and a run was wrong for a group with two such `q`.)
            for why in ["No such", "Invalid"] {
                let said = asked(&Answer::Yes, &no(&format!("{why} quotient constant q")));
                let is_known = matches!(said, Verdict::Known(_));
                assert_eq!(is_known, q.has.contains(&Has::More), "{why}");
            }
            // Each of the two that `check_quot` can want of the package before one of its constants, in its own words. (Dec 29, 2026: `Quot.mk` was missing here, and
            // a run was wrong for a group with a `Quot`, a `Quot.ind` and no `Quot.mk`.)
            for needed in ["Quot", "Quot.mk"] {
                let why = format!(
                    "quotient declaration 'Quot.ind' before the quotient package's '{needed}'"
                );
                let said = asked(&Answer::Yes, &no(&why));
                let is_known = matches!(said, Verdict::Known(_));
                assert_eq!(is_known, q.has.contains(&Has::More), "{needed}");
            }
            // a name that two modules have, which slean compares at each import
            let twice = no("import G7M1 failed, environment already contains 'v' from G7M0");
            assert!(matches!(asked(&Answer::Yes, &twice), Verdict::Known(_)));
            assert!(is_wrong(asked(&twice, &Answer::Yes)));
        }
    }

    /// spec 040 FR134: past its time or its memory a checker has given no answer, whatever it had said by then: official Lean's leaves the question
    /// out, and slean's is wrong.
    #[test]
    fn who_is_ended_by_a_limit_has_given_no_answer() {
        let q = Question::of("W51", "W51M1\t").unwrap();
        for exit in [Exit::Memory, Exit::Timeout, Exit::Deadlock] {
            let ended = Answer::at(&exit, "uncaught exception: no");
            assert_eq!(ended, Answer::Late(exit.to_string()));
            for slean in [Answer::Yes, Answer::No("no".into())] {
                assert!(matches!(verdict(&q, &ended, &slean), Verdict::LeftOut(_)));
            }
            for stock in [Answer::Yes, Answer::No("no".into())] {
                assert!(matches!(verdict(&q, &stock, &ended), Verdict::Wrong(_)));
            }
        }
        assert_eq!(Answer::at(&Exit::Code(0), ""), Answer::Yes);
        assert!(matches!(Answer::at(&Exit::Signal(11), ""), Answer::None(_)));
    }

    /// spec 040 FR134: a program that grows without an end is ended, with what it started, and that's no answer.
    #[test]
    fn a_program_that_grows_is_ended() {
        let dir = std::env::temp_dir().join(format!("checker-fuzz-grows-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        // (`leanchecker` runs a `lean`, and that's the one that grows)
        let grows = "sh -c 'x=$(head -c 60000000 /dev/zero | tr \"\\000\" x); sleep 4; true'; true";
        let mut spec = Spec::new("sh", &dir).args(["-c", grows]).timeout(LIMIT);
        spec.max_rss_kb = 40 << 10;
        let (exit, said) = end_of(&spec, &dir.join("log")).unwrap();
        assert_eq!(
            Answer::at(&exit, &said),
            Answer::Late(Exit::Memory.to_string())
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR134: a crash is no refusal.
    #[test]
    fn a_crash_is_no_answer() {
        assert_eq!(Answer::of(Some(0), "said"), Answer::Yes);
        assert_eq!(Answer::of(Some(1), " no\n"), Answer::No("no".into()));
        for code in [Some(139), Some(101), None] {
            assert!(matches!(Answer::of(code, ""), Answer::None(_)));
        }
        let panics =
            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none\nbacktrace:";
        assert!(matches!(Answer::of(Some(0), panics), Answer::None(_)));
        assert!(matches!(Answer::of(Some(1), panics), Answer::No(_)));
    }
}
