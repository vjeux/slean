//! spec 044 FR22: `cargo xtask import-plans`. One process imports a package's modules again and again, some of them at once, while
//! their files are replaced, taken away and put back in two directories of its search path, and a link that's on it is turned from
//! one to the other. Each environment that it gets has to
//! answer as stock Lean's does in a process of its own that comes to the same place. The plans are random; a seed's are the same
//! each time. (Six shortcuts of an import believe what an earlier one read, each on conditions of its own about files and time, and
//! all the other tests have one such place in mind.)

use crate::util::{Args, TOOLCHAIN_FILE, jobs, par_map, repo_root, stock_dir};
use slean_base::random::Random;
use slean_oracle::asked::Cases;
use slean_oracle::fetch::remove_tree;
use slean_oracle::process::{self, Exit, Spec};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str = "  import-plans [--toolchain DIR] [--stock DIR] [--seed N] [--plans N] [--only I] [--jobs N]
      Checks spec 044 FR22: random plans in which one process imports modules many times while their files change, each
      with slean over stock Lean's files and over its own, on many threads and on one. Every environment's constants, code
      and messages must be stock Lean's (DIR, default $LEAN_SYSROOT). N plans (default 40) of a seed (default 1), or its
      plan I alone; slean's toolchain is DIR (default target/slean-toolchain). A wrong plan's outputs stay under
      target/import-plans.
";

/// The program that goes through a plan.
const ANSWERS: &str = include_str!("import_plans/answers.lean");

/// How many versions of each module there are.
const VERSIONS: u64 = 10;

/// The modules' texts, `{k}` the version's one digit: the files of all versions of a module are of one size, and only what they
/// hold, their inodes and their times tell them apart. `C.I` has something for an import to run in every other version.
const MODULES: [(&str, &str); 5] = [
    (
        "A",
        "module
public section
/-- the documentation of a, 1{k} -/
@[expose] def a : Nat := 1{k}
def hid : Nat := 2{k}
theorem a_eq : a = 1{k} := rfl
class K where k : Nat
instance theK : K := ⟨3{k}⟩
@[simp] theorem hid_simp : hid + 0 = hid := by simp
inductive E where | e{k} | f
macro \"num%\" : term => `(4{k})
private def priv : Nat := 5{k}
@[noinline] def usesPriv (n : Nat) : Nat := priv + n
",
    ),
    (
        "B",
        "module
import C.A
public section
def b : Nat := a + 6{k}
theorem b_nat : (6{k} : Nat) = 6{k} := rfl
",
    ),
    (
        "D",
        "module
public import C.B
import all C.A
public section
def d : Nat := hid + 7{k}
@[expose] def d2 : Nat := 7{k}
",
    ),
    ("I", "def i2 : Nat := 8{k}\n"),
    (
        "N",
        "import C.D
import C.I
import C.A
def n : Nat := i2 + 9{k}
theorem n_a : a = a := rfl
",
    ),
];

/// The version `k` of a module.
fn text((module, text): (&str, &str), k: u64) -> String {
    let runs = match (module, k % 2) {
        ("I", 1) => "initialize i : IO.Ref Nat ← IO.mkRef 8{k}\n",
        _ => "",
    };
    format!("{runs}{text}").replace("{k}", &k.to_string())
}

/// The endings of the files that an import reads.
const FILES: [&str; 6] = [
    "olean",
    "olean.server",
    "olean.private",
    "ir",
    "ir.sig",
    "slean",
];

/// The plan `i` of a seed, for `answers.lean`.
fn plan(seed: u64, i: u64) -> Vec<String> {
    let mut r = Random::of_case(seed, i);
    let mut lines = vec!["path lib1".to_owned(), "turn link lib2".to_owned()];
    for dir in ["lib1", "lib2"] {
        let k = r.below(VERSIONS);
        lines.extend(MODULES.map(|(m, _)| format!("put new {k} {dir} {m}")));
    }
    for _ in 0..14 {
        for _ in 0..*r.pick(&[0, 1, 1, 2, 3]) {
            let dir = *r.pick(&["lib1", "lib1", "lib2"]);
            let m = *r.pick(&["A", "A", "A", "B", "D", "I", "N"]);
            lines.push(match r.chance(2, 25) {
                true => format!("drop {dir} {m}"),
                false => {
                    let how = *r.pick(&["new", "new", "timed", "again"]);
                    format!("put {how} {} {dir} {m}", r.below(VERSIONS))
                }
            });
        }
        if r.chance(3, 20) {
            let dirs = *r.pick(&[
                "lib1 lib2",
                "lib2 lib1",
                "lib2",
                "lib1",
                "link",
                "link lib1",
            ]);
            lines.push(format!("path {dirs}"));
        }
        // (the files that the search path names are others without a change of any directory)
        if r.chance(3, 20) {
            lines.push(format!("turn link {}", r.pick(&["lib1", "lib2"])));
        }
        // (an earlier question again, its modules' files the same or others by now)
        let before = lines.iter().filter(|l| l.starts_with("ask "));
        let before: Vec<String> = before.cloned().collect();
        if !before.is_empty() && r.chance(3, 10) {
            lines.push(r.pick(&before).clone());
            continue;
        }
        let at_once = *r.pick(&[1, 1, 1, 2, 4]);
        let asks: Vec<String> = (0..at_once).map(|_| ask(&mut r, at_once == 1)).collect();
        let ask = format!("ask {}", asks.join(" | "));
        lines.push(ask.clone());
        // (and right away with one module more behind its own: an environment that was kept is made longer)
        if at_once == 1 && r.chance(2, 5) {
            let all = &["A", "B", "D", "I", "N"];
            let more = match ask.starts_with("ask private") {
                true => r.pick(all),
                false => r.pick(&all[..3]),
            };
            lines.push(format!("{ask} {more}"));
        }
    }
    lines
}

/// One import. (Initializers run only where it's `alone`: stock Lean's aren't made for two imports at once.)
fn ask(r: &mut Random, alone: bool) -> String {
    let level = *r.pick(&[
        "private", "private", "private", "private", "exported", "exported", "server",
    ]);
    let mut modules = MODULES.map(|(m, _)| m);
    r.shuffle(&mut modules);
    let mut modules = modules[..*r.pick(&[1, 1, 2, 3])].to_vec();
    if level != "private" {
        // (what shows less than all of a module is for those of the module system)
        modules.retain(|m| ["A", "B", "D"].contains(m));
        if modules.is_empty() {
            modules.push("A");
        }
    }
    let modules = modules.into_iter().map(|m| {
        let flags = [":all", ":meta", ":priv"].map(|f| if r.chance(1, 5) { f } else { "" });
        format!("{m}{}", flags.concat())
    });
    let modules: Vec<String> = modules.collect();
    let initializers = u8::from(alone && r.chance(3, 4));
    let end = *r.pick(&["dropped", "freed", "leaked", "leaked"]);
    format!("{level} {initializers} {end} {}", modules.join(" "))
}

/// The questions of a plan: each one's line, counted from 1, and its place there.
fn questions(plan: &[String]) -> Vec<(usize, usize)> {
    let of = |(i, line): (usize, &String)| {
        let n = line
            .strip_prefix("ask ")
            .map_or(0, |a| a.split('|').count());
        (0..n).map(move |k| (i + 1, k))
    };
    plan.iter().enumerate().flat_map(of).collect()
}

/// The plan up to one of its questions, which is the only one.
fn up_to(plan: &[String], (line, k): (usize, usize)) -> Vec<String> {
    let asked = |i: usize, l: &String| match (l.strip_prefix("ask "), i + 1 == line) {
        (None, _) => l.clone(),
        (Some(asks), true) => format!("ask {}", asks.split('|').nth(k).unwrap_or_default().trim()),
        (Some(_), false) => String::new(),
    };
    let upto = plan.iter().take(line).enumerate();
    upto.map(|(i, l)| asked(i, l)).collect()
}

/// The answers that a process printed, each by the number of its line and its place there; and [`THROUGH`], where it came to its end.
type Answers = BTreeMap<String, String>;

/// The last line of `answers.lean`: all that it had to say is printed.
const THROUGH: &str = "through";

fn answers(printed: &str) -> Answers {
    let mut all = Answers::new();
    let mut of = String::new();
    for line in printed.lines() {
        match line.starts_with("  ") {
            true => {
                let answer = all.entry(of.clone()).or_default();
                *answer += line;
                *answer += "\n";
            }
            false if line == THROUGH => {
                all.insert(line.to_owned(), String::new());
            }
            false => of = line.to_owned(),
        }
    }
    all
}

/// Whose toolchain goes through a plan, over whose files, and with which variables.
struct Side {
    name: &'static str,
    stock: bool,
    files: &'static str,
    env: &'static [(&'static str, &'static str)],
}

/// Stock Lean, and slean each way.
const STOCK: Side = Side {
    name: "stock",
    stock: true,
    files: "stock",
    env: &[],
};
const SIDES: [Side; 4] = [
    Side {
        name: "oleans",
        stock: false,
        files: "stock",
        env: &[("SLEAN_PACK", "0")],
    },
    Side {
        name: "oleans-one-thread",
        stock: false,
        files: "stock",
        env: &[("SLEAN_PACK", "0"), ("LEAN_NUM_THREADS", "1")],
    },
    Side {
        name: "packs",
        stock: false,
        files: "slean",
        env: &[],
    },
    Side {
        name: "packs-one-thread",
        stock: false,
        files: "slean",
        env: &[("LEAN_NUM_THREADS", "1")],
    },
];

/// What the loader says (`SLEAN_LOG=env-loader`) where an import takes a whole environment that an earlier one left: the same one
/// again, and one with more modules. The plans have to come to both, or they'd show nothing about them.
const SHORTCUTS: [&str; 2] = ["kept", "extend"];

/// What a run of `answers.lean` said, how it ended, and how often it took each of the [`SHORTCUTS`].
struct Run {
    exit: Exit,
    answers: Answers,
    took: [usize; SHORTCUTS.len()],
}

struct Check {
    slean: PathBuf,
    stock: PathBuf,
    /// `target/import-plans`.
    dir: PathBuf,
}

impl Check {
    /// A program of a toolchain, with nothing of ours in its environment but `env`.
    fn program(&self, stock: bool, name: &str, cwd: &Path, env: &[(&str, &str)]) -> Spec {
        let bin = if stock { &self.stock } else { &self.slean }.join("bin");
        let mut spec = slean_oracle::toolchain::clean_env(Spec::new(bin.join(name), cwd));
        let path = format!("{}:/usr/bin:/bin", bin.display());
        spec = spec
            .env("PATH", path)
            .env("XDG_CACHE_HOME", self.dir.join("cache"));
        spec = spec.env("SLEAN_CDN", "0").timeout(Duration::from_secs(900));
        env.iter().fold(spec, |spec, (k, v)| spec.env(*k, *v))
    }

    /// The files of the version `k` as one of the two Lakes builds them, in `versions/{stock,slean}/k`.
    fn build(&self, stock: bool, k: u64) -> Result<(), String> {
        let whose = if stock { "stock" } else { "slean" };
        let ws = self.dir.join(format!("build/{whose}{k}"));
        let to = self.dir.join(format!("versions/{whose}/{k}"));
        let failed = |e: std::io::Error| format!("{}: {e}", ws.display());
        std::fs::create_dir_all(ws.join("C")).map_err(failed)?;
        std::fs::create_dir_all(&to).map_err(failed)?;
        let config = "name = \"c\"\ndefaultTargets = [\"C\"]\n[[lean_lib]]\nname = \"C\"\nglobs = [\"C.+\"]\n";
        std::fs::write(ws.join("lakefile.toml"), config).map_err(failed)?;
        std::fs::write(ws.join("lean-toolchain"), TOOLCHAIN_FILE).map_err(failed)?;
        for module in MODULES {
            let file = ws.join(format!("C/{}.lean", module.0));
            std::fs::write(file, text(module, k)).map_err(failed)?;
        }
        let log = ws.with_extension("log");
        let lake = self
            .program(stock, "lake", &ws, &[])
            .args(["build", "--no-cache"]);
        process::run_checked(&lake, &log, "lake build")?;
        for (m, _) in MODULES {
            for end in FILES {
                let file = ws.join(format!(".lake/build/lib/lean/C/{m}.{end}"));
                if file.is_file() {
                    std::fs::copy(&file, to.join(format!("{m}.{end}"))).map_err(failed)?;
                }
            }
        }
        Ok(())
    }

    /// `side` goes through `plan` in the directory `name`.
    fn run(&self, side: &Side, plan: &[String], name: &str) -> Result<Run, String> {
        let at = self.dir.join("runs").join(name);
        let failed = |e: std::io::Error| format!("{}: {e}", at.display());
        std::fs::create_dir_all(at.join("w")).map_err(failed)?;
        std::fs::write(at.join("plan"), plan.join("\n") + "\n").map_err(failed)?;
        let args = [
            Path::new("--run"),
            &self.dir.join("answers.lean"),
            &at.join("plan"),
            &self.dir.join("versions").join(side.files),
        ];
        let log = at.join("loader");
        let lean = self
            .program(side.stock, "lean", &at.join("w"), side.env)
            .env("SLEAN_LOG", format!("env-loader={}", log.display()))
            .args(args);
        let out = at.join("out");
        let ended = process::run_split(&lean, &out, &at.join("err"))?;
        let printed = std::fs::read(&out).map_err(failed)?;
        // (stock Lean writes none)
        let log = std::fs::read_to_string(&log).unwrap_or_default();
        remove_tree(&at.join("w"))?;
        Ok(Run {
            exit: ended.exit,
            answers: answers(&String::from_utf8_lossy(&printed)),
            took: SHORTCUTS.map(|s| log.lines().filter(|l| took(l, s)).count()),
        })
    }
}

/// Whether the loader's line `line` says that an import took `shortcut`.
fn took(line: &str, shortcut: &str) -> bool {
    line.split(' ').next() == Some(shortcut)
}

/// What's wrong with a side's answers: one that's neither what stock Lean says in a process of its own (`alone`) nor what it says
/// where one process goes through the plan (`whole`: running a module's initializers changes the process).
fn wrong(alone: &Answers, whole: &Answers, ours: &Answers) -> Vec<String> {
    let differ = alone.iter().filter_map(|(question, stock)| {
        let Some(answer) = ours.get(question) else {
            return Some(format!("{question}: no answer"));
        };
        if answer == stock || whole.get(question) == Some(answer) {
            return None;
        }
        let line = |of: &str, n: usize| of.lines().nth(n).unwrap_or("nothing").trim().to_owned();
        let n = answer.lines().zip(stock.lines());
        let n = n.take_while(|(a, b)| a == b).count();
        let (a, b) = (line(answer, n), line(stock, n));
        Some(format!("{question}: `{a}`, where stock Lean says `{b}`"))
    });
    differ.collect()
}

/// `cargo xtask import-plans`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let options = ["toolchain", "stock", "seed", "plans", "only", "jobs"];
    let args = Args::parse(args, &options)?;
    args.check(&options)?;
    let number = |name: &str, default: u64| match args.value(name) {
        Some(n) => n.parse().map_err(|e| format!("--{name} {n}: {e}")),
        None => Ok(default),
    };
    let seed = number("seed", 1)?;
    let plans = match args.value("only") {
        Some(_) => {
            let i = number("only", 0)?;
            i..i + 1
        }
        None => 0..number("plans", 40)?,
    };
    let absolute =
        |p: PathBuf| std::path::absolute(&p).map_err(|e| format!("{}: {e}", p.display()));
    let slean = args.value("toolchain").map(PathBuf::from);
    let check = Check {
        slean: absolute(slean.unwrap_or_else(|| repo_root().join("target/slean-toolchain")))?,
        stock: absolute(stock_dir(args.value("stock"))?)?,
        dir: repo_root().join("target/import-plans"),
    };
    // (stock Lean, asked question after question by one process, comes to 7 GiB on average and 15 at most, slean to 1.3; a process with
    // one question holds 500 MiB)
    let jobs = jobs(&args, 3 * slean_oracle::room::GIB);
    remove_tree(&check.dir)?;
    std::fs::create_dir_all(&check.dir).map_err(|e| format!("{}: {e}", check.dir.display()))?;
    let program = check.dir.join("answers.lean");
    std::fs::write(&program, ANSWERS).map_err(|e| format!("{}: {e}", program.display()))?;
    let versions = [true, false]
        .into_iter()
        .flat_map(|s| (0..VERSIONS).map(move |k| (s, k)));
    let versions: Vec<_> = versions.collect();
    let built = par_map(&versions, jobs.div_ceil(4), |&(stock, k)| {
        check.build(stock, k)
    });
    built.into_iter().collect::<Result<Vec<()>, _>>()?;

    // Each plan whole, which takes longest, and then its questions one by one.
    let plans: Vec<(u64, Vec<String>)> = plans.map(|i| (i, plan(seed, i))).collect();
    type Asked<'a> = (usize, &'a Side, Option<(usize, usize)>);
    let whole = (0..plans.len()).flat_map(|p| {
        let sides = std::iter::once(&STOCK).chain(&SIDES);
        sides.map(move |side| (p, side, None))
    });
    let one_by_one = plans.iter().enumerate().flat_map(|(p, (_, plan))| {
        questions(plan)
            .into_iter()
            .map(move |q| (p, &STOCK, Some(q)))
    });
    let all: Vec<Asked> = whole.chain(one_by_one).collect();
    let ran = par_map(&all, jobs, |&(p, side, question)| {
        let (i, plan) = &plans[p];
        match question {
            None => check.run(side, plan, &format!("{i}-{}", side.name)),
            Some(q) => check.run(side, &up_to(plan, q), &format!("{i}-alone-{}.{}", q.0, q.1)),
        }
    });
    let ran = ran.into_iter().collect::<Result<Vec<Run>, _>>()?;

    let mut key = slean_oracle::hash::KeyBuilder::new("import-plans");
    key.str(ANSWERS);
    for (_, plan) in &plans {
        key.str(&plan.join("\n"));
    }
    let mut said = Cases::new(key.finish());
    let (mut asked, mut unanswered, mut bad) = (0, Vec::new(), Vec::new());
    for (p, (i, _)) in plans.iter().enumerate() {
        let of_plan = || all.iter().zip(&ran).filter(move |((q, ..), _)| *q == p);
        let mut alone = Answers::new();
        for (&(.., question), run) in of_plan() {
            let Some((line, k)) = question else { continue };
            asked += 1;
            // (it's the only one there, so the first of its line)
            match answered(run, &format!("{line}.0")) {
                Some(answer) => {
                    alone.insert(format!("{line}.{k}"), answer.clone());
                }
                None => {
                    unanswered.push(format!("plan {i}, {line}.{k}: {}", run.exit));
                    let why = format!("stock Lean has no answer: {}", run.exit);
                    said.left_out.insert(format!("plan {i} {line}.{k}"), why);
                }
            }
        }
        let wholes: Vec<_> = of_plan().filter(|((.., q), _)| q.is_none()).collect();
        let stock = wholes.iter().find(|((_, side, _), _)| side.stock);
        let stock = &stock.expect("each plan is run by stock Lean").1.answers;
        let before = bad.len();
        for ((_, side, _), run) in wholes.iter().filter(|((_, side, _), _)| !side.stock) {
            let mut of = wrong(&alone, stock, &run.answers);
            let question = |w: &String| w.split(": ").next().unwrap_or_default().to_string();
            (said.wrong).extend(of.iter().map(|w| format!("plan {i} {}", question(w))));
            if run.exit != Exit::Code(0) {
                of.push(run.exit.to_string());
                said.wrong.insert(format!("plan {i}"));
            }
            bad.extend(
                of.into_iter()
                    .map(|w| format!("plan {i}, {}, {w}", side.name)),
            );
        }
        if bad.len() == before {
            for (&(_, side, question), _) in of_plan() {
                let name = match question {
                    None => side.name.to_owned(),
                    Some((line, k)) => format!("alone-{line}.{k}"),
                };
                remove_tree(&check.dir.join("runs").join(format!("{i}-{name}")))?;
            }
        }
    }
    println!("{}", said.line());
    let took = |k: usize| ran.iter().map(|run| run.took[k]).sum::<usize>();
    let took: Vec<(&str, usize)> = (0..)
        .map(took)
        .zip(SHORTCUTS)
        .map(|(n, s)| (s, n))
        .collect();
    println!(
        "import-plans, seed {seed}: {} plans with {asked} imports, each {} ways; {} answers aren't stock Lean's; stock Lean itself had none for {}; whole environments taken again: {}",
        plans.len(),
        SIDES.len(),
        bad.len(),
        unanswered.len(),
        took.iter()
            .map(|(s, n)| format!("{n} {s}"))
            .collect::<Vec<_>>()
            .join(", "),
    );
    if args.value("only").is_none() {
        let never = took.iter().filter(|(_, n)| *n == 0);
        bad.extend(never.map(|(s, _)| {
            format!("no import took the shortcut `{s}`: the plans don't come there any more")
        }));
    }
    bad.extend(too_few_answers(asked, &unanswered));
    match bad.is_empty() {
        true => Ok(()),
        false => {
            bad.truncate(40);
            Err(format!(
                "import-plans (again: --seed {seed} --only PLAN; outputs in {}):\n{}",
                check.dir.join("runs").display(),
                bad.join("\n")
            ))
        }
    }
}

/// Stock Lean's answer to `question`, of a process that said all that it had to say. How that ended doesn't matter: stock Lean itself
/// crashes after about one of 20, as it frees an environment whose modules' initializers ran, and uses it again at its end. (slean's
/// processes have to end well, each: [`run_cmd`] asks for that beside their answers.)
fn answered<'a>(run: &'a Run, question: &str) -> Option<&'a String> {
    let through = run.answers.contains_key(THROUGH);
    run.answers.get(question).filter(|_| through)
}

/// What's wrong where stock Lean ended without an answer to more than one of a hundred of the imports `asked` for: nothing is compared there.
/// (That a module's file is gone, or that two modules have one name, is an answer. On a machine without room for it stock Lean is killed.)
fn too_few_answers(asked: usize, unanswered: &[String]) -> Option<String> {
    (asked == 0 || unanswered.len() * 100 > asked).then(|| {
        let first = unanswered.iter().take(3).cloned().collect::<Vec<_>>();
        format!(
            "stock Lean ended without an answer to {} of the {asked} imports, which nothing is compared with: {}",
            unanswered.len(),
            first.join("; ")
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR22: an answer counts where the process said all, whatever became of it afterwards, and one that was cut short doesn't.
    #[test]
    fn an_answer_counts_where_it_is_whole() {
        let run = |printed: &str, exit| Run {
            exit,
            answers: answers(printed),
            took: [0, 0],
        };
        let whole = "7.0\n  3 modules\n  a runs: 11\nthrough\n";
        let said = "  3 modules\n  a runs: 11\n".to_owned();
        for exit in [Exit::Code(0), Exit::Signal(11)] {
            assert_eq!(answered(&run(whole, exit), "7.0"), Some(&said));
        }
        for cut in ["", "7.0\n  3 modules\n", "7.0\n  3 modules\n  a runs: 11\n"] {
            assert_eq!(answered(&run(cut, Exit::Signal(11)), "7.0"), None);
        }
    }

    /// spec 044 FR22: where stock Lean itself ends without an answer more than now and then, that's what is said, and how it ended.
    #[test]
    fn imports_that_stock_lean_has_no_answer_to_are_named() {
        let ended: Vec<String> = (0..11)
            .map(|k| format!("plan 3, {k}.0: killed by signal 9"))
            .collect();
        assert_eq!(too_few_answers(1000, &ended[..10]), None);
        let said = too_few_answers(1000, &ended).unwrap();
        assert!(
            said.contains("11 of the 1000") && said.contains("plan 3, 0.0: killed by signal 9"),
            "{said}"
        );
        assert!(too_few_answers(0, &[]).is_some());
    }

    /// spec 044 FR22: a seed's plan is the same each time and another seed's is another; the plans have every kind of step in them,
    /// and each question is asked alone where the plan comes to it.
    #[test]
    fn a_plan_is_its_seeds() {
        assert_eq!(plan(3, 7), plan(3, 7));
        assert!(plan(3, 7) != plan(3, 8) && plan(3, 7) != plan(4, 7));
        let all: Vec<String> = (0..40).flat_map(|i| plan(1, i)).collect();
        let kinds = [
            "put new ",
            "put timed ",
            "put again ",
            "drop ",
            "path lib2 lib1",
            "path link",
            "turn link lib1",
            " leaked ",
            "ask private 1 ",
            "ask exported ",
            " | server ",
        ];
        for kind in kinds {
            assert!(all.iter().any(|l| l.contains(kind)), "{kind}");
        }
        let plan = ["path lib1", "ask private 1 0 A", "drop lib1 A"];
        let plan = plan
            .into_iter()
            .chain(["ask server 0 0 A | private 0 1 B:all"]);
        let plan: Vec<String> = plan.map(String::from).collect();
        assert_eq!(questions(&plan), [(2, 0), (4, 0), (4, 1)]);
        let last = ["path lib1", "", "drop lib1 A", "ask private 0 1 B:all"];
        assert_eq!(up_to(&plan, (4, 1)), last);
        assert_eq!(up_to(&plan, (2, 0)), plan[..2]);
    }

    /// spec 044 FR22: an answer is wrong where stock Lean gives it neither alone nor in one process, and so is a missing one.
    #[test]
    fn an_answer_that_stock_lean_never_gives_is_wrong() {
        let alone =
            answers("2.0\n  3 modules\n  a runs: 11\n4.0\n  a runs: 12\n4.1\n  error: none\n");
        assert_eq!(alone["2.0"], "  3 modules\n  a runs: 11\n");
        let whole = answers("2.0\n  3 modules\n  a runs: 11\n4.0\n  a runs: 13\n");
        assert!(wrong(&alone, &whole, &alone).is_empty());
        let ours = answers("2.0\n  3 modules\n  a runs: 12\n4.0\n  a runs: 13\n");
        let said = [
            "2.0: `a runs: 12`, where stock Lean says `a runs: 11`",
            "4.1: no answer",
        ];
        assert_eq!(wrong(&alone, &whole, &ours), said);
    }

    /// spec 044 FR22: which of the loader's lines say that an import took a whole environment again.
    #[test]
    fn the_loader_says_which_shortcut_it_took() {
        let of = |line| SHORTCUTS.map(|s| took(line, s));
        assert_eq!(of("kept 1042"), [true, false]);
        assert_eq!(
            of("extend 1042 1044 memory (3 ms: reading 1)"),
            [false, true]
        );
        assert_eq!(
            of("cold 1044 the kept import declined (90 ms)"),
            [false, false]
        );
        assert_eq!(
            of("extend: the constant maps are built for 5 constants"),
            [false, false]
        );
    }

    /// spec 044 FR22: all versions of a module that an import runs nothing of are of one length.
    #[test]
    fn the_versions_of_a_module_are_of_one_length() {
        for module in MODULES {
            let lengths = [0, 2, 4].map(|k| text(module, k).len());
            assert!(lengths.iter().all(|n| *n == lengths[0]), "{}", module.0);
            assert!(!text(module, 3).contains("{k}"));
        }
        assert!(text(MODULES[3], 1).starts_with("initialize"));
    }
}
