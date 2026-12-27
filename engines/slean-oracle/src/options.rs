//! `cargo xtask oracle options` (spec 040 FR127): Lean's own tests with options set otherwise, on both sides.
//!
//! An option turns on code that no test may reach. What `backward.do.legacy` turns on was wrong on two Lean versions for as long as
//! slean has had them, and nothing said so (GitHub #59: the body of a `while` never ran). So each file of `tests/elab` runs with some
//! options drawn at random, half of them `backward.…`, whose code Lean keeps for older packages, and must say and end as in stock Lean.
//! Where one doesn't, options are left out again, one after the other, until none can go, and those left are named.
//!
//! Most options change what one test in a hundred says, and a run asks for each in some fifty. So there are files made for this
//! ([`MADE`]), which say much of many kinds: each is asked with every value of every option.
//!
//! `data/options-differences.txt` has what is known to differ. Each run asks for those too: one that differs no more fails the run.

use crate::asked::Cases;
use crate::corpora::lean_tests::{REV, URL};
use crate::fetch;
use crate::hash::KeyBuilder;
use crate::normalize;
use crate::pool::{self, Job};
use crate::process::{self, Exit, Spec};
use crate::room::{AtOnce, MIB};
use crate::slean::Slean;
use crate::toolchain::{self, Reference};
use slean_base::random::Random;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// Prints Lean's options.
const PROGRAM: &str = include_str!("../data/options.lean");

/// What may differ.
const LIST: &str = include_str!("../data/options-differences.txt");

/// The files that are asked with every value of every option, by the name that each has beside Lean's tests.
const MADE: [(&str, &str); 5] = [
    (
        "made_a_module.lean",
        include_str!("../data/options/a_module.lean"),
    ),
    (
        "made_commands.lean",
        include_str!("../data/options/commands.lean"),
    ),
    (
        "made_limits.lean",
        include_str!("../data/options/limits.lean"),
    ),
    (
        "made_macros.lean",
        include_str!("../data/options/macros.lean"),
    ),
    (
        "made_terms.lean",
        include_str!("../data/options/terms.lean"),
    ),
];

/// How many options have to show in one of them. (164 of 253 did with Lean 4.36.0.)
const SHOW: usize = 120;

/// The options that aren't drawn, by how their names begin.
const LEFT_OUT: &[&str] = &[
    // They print more, or when and where Lean runs, and other checks ask for them.
    "diagnostics",
    "maxTraceChildren",
    "printMessageEndPos",
    "profiler",
    "stderrAsMessages",
    "trace.",
    // They say to a `lean` what started it, and with what.
    "Elab.inServer",
    "compiler.inLeanIR",
    "experimental.module",
    "internal.",
    "interpreter.",
    "sat.solver",
    "server.",
    "weak.",
    // Limits that slean counts otherwise (DIFFERENCES.md), and the one of errors, which hides what comes after them.
    "maxErrors",
    "maxHeartbeats",
    "maxRecDepth",
    "max_memory",
    "synthInstance.maxHeartbeats",
    "timeout",
    // A constant that isn't checked is one all the same in slean (DIFFERENCES.md).
    "debug.skipKernelTC",
];

/// How many options a file gets at most.
const MOST: usize = 8;

/// What a file may take on a side.
const TIME: Duration = Duration::from_secs(300);

/// How often each side is asked for a file where the two differ and one of them says now this, now that.
const ASKED: usize = 8;

/// How many files are asked with fewer options where they differ. (With a slean that is broken all of them do.)
const TRIED: usize = 60;

/// How many differences a failure shows.
const SHOWN: usize = 20;

pub struct Options {
    /// Only the files whose name holds this.
    pub filter: String,
    pub seed: u64,
    pub jobs: AtOnce,
}

/// How many files run at once: `asked`, or up to a hundred.
pub fn at_once(asked: Option<usize>) -> AtOnce {
    AtOnce::of(asked, 1100 * MIB).at_most(100)
}

/// An option, with the values that it's given: none is the one it has.
#[derive(Debug, PartialEq)]
struct Setting {
    name: String,
    values: Vec<String>,
}

impl Setting {
    /// The option of a line that [`PROGRAM`] prints: its name, its type and its value. None for a type that nothing is drawn of.
    fn of(line: &str) -> Option<Setting> {
        let [name, ty, value] = line.split('\t').collect::<Vec<_>>()[..] else {
            return None;
        };
        let values = match ty {
            "Bool" => vec![(value == "false").to_string()],
            "Nat" => {
                let n: u64 = value.parse().ok()?;
                let others = BTreeSet::from([0, 1, n / 2, 2 * n + 1]);
                let others = others.into_iter().filter(|other| *other != n);
                others.map(|other| other.to_string()).collect()
            }
            _ => return None,
        };
        let name = name.to_string();
        Some(Setting { name, values })
    }

    fn is_backward(&self) -> bool {
        self.name.starts_with("backward.")
    }

    /// Each of its values as `name=value`.
    fn all(&self) -> impl Iterator<Item = String> + '_ {
        self.values
            .iter()
            .map(|value| format!("{}={value}", self.name))
    }
}

/// The options that a file gets, `backward.…` ones and others, each as `name=value`.
fn drawn(rng: &mut Random, backward: &[Setting], others: &[Setting]) -> Vec<String> {
    let mut drawn = BTreeMap::new();
    for _ in 0..=rng.below(MOST) {
        let setting = match rng.chance(1, 2) {
            true => rng.pick(backward),
            false => rng.pick(others),
        };
        let value = rng.pick(&setting.values);
        drawn.entry(&setting.name).or_insert(value);
    }
    let said = drawn.iter().map(|(name, value)| format!("{name}={value}"));
    said.collect()
}

/// A line of the list: `<file> <name>=<value>…  # why`, the options with which the file differs; or `~<file> <name>=<value>  # why`
/// for an option with which others do, too, and which isn't drawn. ([`MADE`] is asked with it all the same.)
#[derive(Debug, PartialEq)]
struct Listed {
    file: String,
    options: Vec<String>,
    is_drawn: bool,
}

fn parse_list(text: &str) -> Result<Vec<Listed>, String> {
    let lines = text.lines().map(str::trim);
    let lines = lines.filter(|l| !l.is_empty() && !l.starts_with('#'));
    let entry = |line: &str| {
        let (what, why) = line.split_once("  # ")?;
        let mut words = what.split(' ').map(str::to_string);
        let file = words.next()?;
        let mut options: Vec<String> = words.collect();
        options.sort();
        let is_drawn = !file.starts_with('~');
        let is_right = !why.trim().is_empty()
            && !options.is_empty()
            && options.iter().all(|o| o.contains('='))
            && (is_drawn || options.len() == 1);
        is_right.then(|| Listed {
            file: file.trim_start_matches('~').to_string(),
            options,
            is_drawn,
        })
    };
    let entry = |l| entry(l).ok_or_else(|| format!("data/options-differences.txt: {l:?}"));
    lines.map(entry).collect()
}

/// `text`, a Lean file, where each docstring of a `#guard_msgs` that has a number of the name generator's (`?m.12`) is a comment: slean
/// takes any number there (DIFFERENCES.md), stock Lean only that one, which is another as soon as an option is. Without the docstring both
/// say what the messages are, and these are compared up to their numbers. No position changes.
fn without_numbered_guards(text: &str) -> String {
    let is_numbered = |doc: &str| {
        ["?m.", "?u.", "_uniq.", "_fvar."].iter().any(|kind| {
            let mut after = doc.split(kind).skip(1);
            after.any(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
        })
    };
    let mut out = text.to_string();
    for (at, _) in text.match_indices("#guard_msgs") {
        let before = text[..at].trim_end();
        let start = before.rfind("/--").filter(|_| before.ends_with("-/"));
        if let Some(start) = start.filter(|start| is_numbered(&before[*start..])) {
            out.replace_range(start..start + 3, "/- ");
        }
    }
    out
}

/// `text`, a Lean file, whose own limits of heartbeats are all 0, no limit, written with as many digits: no position changes.
fn without_limits(text: &str) -> String {
    let mut out = text.to_string();
    for (at, word) in text.match_indices("maxHeartbeats ") {
        let number = at + word.len();
        let digits = text[number..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count();
        out.replace_range(number..number + digits, &"0".repeat(digits));
    }
    out
}

/// What a side says of a file.
#[derive(Clone)]
struct Answer {
    exit: Exit,
    said: String,
}

impl Answer {
    fn is(&self, other: &Answer) -> bool {
        self.exit == other.exit && normalize::same_output(&self.said, &other.said)
    }

    /// Whether the process ended by a fault of its own, or for good didn't end. (One that's killed, `SIGKILL`, was so by the machine.)
    fn is_crash(&self) -> bool {
        match self.exit {
            Exit::Signal(signal) => signal != 9,
            Exit::Deadlock => true,
            Exit::Code(_) | Exit::Timeout | Exit::Memory => false,
        }
    }
}

/// How a file ends on both sides, with the same options.
enum Asked {
    /// With what both say.
    Same(Answer),
    /// The same, after it had differed: what one of the two says now, the other says another time.
    SameWhenAskedAgain,
    /// Stock Lean doesn't come to its end.
    Unanswered,
    /// Stock Lean's answer and slean's.
    Differs(Answer, Answer),
}

/// A file that differs with these options, and without any of them doesn't.
#[derive(Debug)]
struct Find {
    file: String,
    options: Vec<String>,
    /// What it says, as lines of both sides.
    how: String,
    /// Whether it's the same where heartbeats have no limit.
    by_heartbeats: bool,
    /// The file by itself where its options were drawn, else with those that it's always asked with: a name that it has in each run with the same seed.
    case: String,
    /// Whether slean crashes, once at least: nothing excuses that.
    is_crash: bool,
}

/// `options` without those that can go: what's left is needed, each of them, for `differs` to find a difference. `found`: the one with
/// all of them.
fn fewest<T>(
    mut options: Vec<String>,
    mut found: T,
    differs: impl Fn(&[String]) -> Result<Option<T>, String>,
) -> Result<(Vec<String>, T), String> {
    let mut i = 0;
    while i < options.len() {
        let mut fewer = options.clone();
        fewer.remove(i);
        match differs(&fewer)? {
            Some(still) => (options, found) = (fewer, still),
            None => i += 1,
        }
    }
    Ok((options, found))
}

/// What both sides say, `ask(false)` for stock Lean and `ask(true)` for slean. Some tests say what comes first, and so now this, now that: where the
/// two differ they're asked again, and they're the same once one has said what the other has. What each side says twice, and the other doesn't, is
/// a difference. Where one of them wavers, both are asked up to [`ASKED`] times. A crash of slean's is a difference at once, whatever comes of asking
/// again: one that comes now and then is one all the same.
fn ask_both(mut ask: impl FnMut(bool) -> Result<Answer, String>) -> Result<Asked, String> {
    let (mut stock, mut slean) = (Vec::new(), Vec::new());
    let wavers = |said: &[Answer]| said.iter().any(|a| !a.is(&said[0]));
    loop {
        let one = ask(false)?;
        // (stock Lean's stack ends in some of its tests, with an option that has it do more)
        if one.exit.limit() || matches!(one.exit, Exit::Signal(_)) {
            return Ok(Asked::Unanswered);
        }
        let other = ask(true)?;
        stock.push(one.clone());
        slean.push(other.clone());
        if other.is_crash() {
            return Ok(Asked::Differs(one, other));
        }
        let times = stock.len();
        if stock.iter().any(|a| slean.iter().any(|b| a.is(b))) {
            return Ok(match times {
                1 => Asked::Same(one),
                _ => Asked::SameWhenAskedAgain,
            });
        }
        if times >= ASKED || times >= 2 && !wavers(&stock) && !wavers(&slean) {
            return Ok(Asked::Differs(one, other));
        }
    }
}

/// Lean's tests on both sides.
struct Sides<'a> {
    reference: &'a Reference,
    slean: &'a Slean,
    /// Each side's own copy of the tests, as they write files, and beside them what each file said.
    dir: PathBuf,
    said: AtomicUsize,
}

impl Sides<'_> {
    fn new<'a>(
        reference: &'a Reference,
        slean: &'a Slean,
        tests: &Path,
        dir: PathBuf,
    ) -> Result<Sides<'a>, String> {
        fetch::remove_tree(&dir)?;
        for copy in [false, true].map(|of_slean| dir.join(side(of_slean))) {
            fetch::copy_tree(tests, &copy, &[])?;
            for (name, text) in MADE {
                std::fs::write(copy.join(name), text).map_err(|e| format!("{name}: {e}"))?;
            }
            for name in lean_files(&copy)? {
                let file = copy.join(name);
                let failed = |e| format!("{}: {e}", file.display());
                let text = std::fs::read(&file).map_err(failed)?;
                // (some of the tests are about text that isn't UTF-8)
                let Ok(text) = String::from_utf8(text) else {
                    continue;
                };
                let without = without_numbered_guards(&text);
                if without != text {
                    std::fs::write(&file, without).map_err(failed)?;
                }
            }
        }
        std::fs::create_dir_all(dir.join("said")).map_err(|e| e.to_string())?;
        Ok(Sides {
            reference,
            slean,
            dir,
            said: AtomicUsize::new(0),
        })
    }

    fn ask(&self, of_slean: bool, file: &str, options: &[String]) -> Result<Answer, String> {
        let dir = self.dir.join(side(of_slean));
        let spec = match of_slean {
            true => {
                let bin = &self.slean.bin;
                // (some of the tests start a `lean`)
                let path = toolchain::path_with(bin.parent().expect("a file's directory"));
                let spec = toolchain::clean_env(Spec::new(bin, &dir)).env("PATH", path);
                self.slean.apply(spec)
            }
            false => self.reference.spec("lean", &dir),
        };
        let set = options.iter().map(|o| format!("-D{o}"));
        let spec = spec.arg("-DmaxErrors=0").args(set).arg(file);
        // (thousands of these run, some hundred at once; a panic's backtrace is the native stack)
        let spec = spec.env("LEAN_NUM_THREADS", "2").env("LEAN_BACKTRACE", "0");
        let n = self.said.fetch_add(1, Ordering::Relaxed);
        let to = self.dir.join("said").join(format!("{n}.txt"));
        let exit = process::run(&spec.timeout(TIME), &to)?.exit;
        let said = std::fs::read(&to).map_err(|e| format!("{}: {e}", to.display()))?;
        let _ = std::fs::remove_file(&to);
        let said = String::from_utf8_lossy(&said).replace(&*dir.to_string_lossy(), "<dir>");
        Ok(Answer { exit, said })
    }

    /// Both sides' answers: see [`ask_both`].
    fn compare(&self, file: &str, options: &[String]) -> Result<Asked, String> {
        ask_both(|of_slean| self.ask(of_slean, file, options))
    }

    fn differs(&self, file: &str, options: &[String]) -> Result<Option<(Answer, Answer)>, String> {
        Ok(match self.compare(file, options)? {
            Asked::Differs(stock, slean) => Some((stock, slean)),
            Asked::Same(_) | Asked::SameWhenAskedAgain | Asked::Unanswered => None,
        })
    }

    /// Whether `file` is the same where heartbeats have no limit: neither its own nor Lean's.
    fn is_same_without_limits(&self, file: &str, options: &[String]) -> Result<bool, String> {
        let name = format!("unlimited_{file}");
        for dir in [false, true].map(|of_slean| self.dir.join(side(of_slean))) {
            let failed = |e| format!("{}: {e}", dir.join(file).display());
            let text = std::fs::read_to_string(dir.join(file)).map_err(failed)?;
            std::fs::write(dir.join(&name), without_limits(&text)).map_err(failed)?;
        }
        let none = ["maxHeartbeats=0", "synthInstance.maxHeartbeats=0"].map(str::to_string);
        Ok(self.differs(&name, &[options, &none].concat())?.is_none())
    }

    /// The difference of `file` with `options`, `found`, made small.
    fn find(
        &self,
        file: &str,
        case: String,
        options: Vec<String>,
        found: (Answer, Answer),
    ) -> Result<Find, String> {
        static FINDS: AtomicUsize = AtomicUsize::new(0);
        let is_tried = FINDS.fetch_add(1, Ordering::Relaxed) < TRIED;
        let says_so = |a: &Answer| crate::deferred::involves_heartbeats(&a.said);
        let is_crash = found.1.is_crash();
        // (first, since such a file takes a minute each time)
        let by_heartbeats = is_tried
            && !is_crash
            && (says_so(&found.0) || says_so(&found.1))
            && self.is_same_without_limits(file, &options)?;
        let (options, (stock, slean)) = match is_tried && !by_heartbeats {
            true => fewest(options, found, |fewer| {
                // (what's left has to show a crash where this is one, and none where it isn't)
                let differs = self.differs(file, fewer)?;
                Ok(differs.filter(|(_, slean)| slean.is_crash() == is_crash))
            })?,
            false => (options, found),
        };
        let mut how = String::new();
        if stock.exit != slean.exit {
            how = format!("{} where stock Lean has {}\n", slean.exit, stock.exit);
        }
        how += &normalize::line_diff(&stock.said, &slean.said, 24);
        Ok(Find {
            file: file.to_string(),
            options,
            how,
            by_heartbeats,
            case,
            is_crash,
        })
    }
}

/// The name of a side's copy of the tests.
fn side(of_slean: bool) -> &'static str {
    if of_slean { "slean" } else { "stock" }
}

/// The names of the Lean files in `dir`, in order.
fn lean_files(dir: &Path) -> Result<Vec<String>, String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let names = entries.flatten().map(|e| e.file_name());
    let names = names.map(|n| n.to_string_lossy().into_owned());
    let mut names: Vec<String> = names.filter(|n| n.ends_with(".lean")).collect();
    names.sort();
    Ok(names)
}

impl Find {
    fn is_known(&self, list: &[Listed]) -> bool {
        let is = |l: &Listed| l.file == self.file && l.options == self.options;
        !self.is_crash && (self.by_heartbeats || list.iter().any(is))
    }
}

/// What a run's finds come to: how many are known, and what's wrong.
fn judged(finds: &[Find], list: &[Listed]) -> (usize, Vec<String>) {
    let (known, new): (Vec<&Find>, Vec<&Find>) = finds.iter().partition(|f| f.is_known(list));
    let new = new.into_iter().map(|find| {
        let set = find.options.iter().map(|o| format!("-D{o} "));
        let how = find.how.trim_end().replace('\n', "\n  ");
        format!(
            "lean -DmaxErrors=0 {}{} (- stock Lean, + slean):\n  {how}",
            set.collect::<String>(),
            find.file
        )
    });
    (known.len(), new.collect())
}

/// Asks for Lean's `tests/elab` on both sides, each file with some options set otherwise: a summary, or what differs.
pub fn check(
    reference: &Reference,
    slean: &Slean,
    work: &Path,
    opts: &Options,
) -> Result<String, String> {
    let list = parse_list(LIST)?;
    let lean4 = work.join("src").join("lean4");
    fetch::git_checkout(URL, REV, &lean4, &work.join("logs"))?;
    let tests = lean4.join("tests").join("elab");
    let dir = work.join("options").join(std::process::id().to_string());
    let sides = Sides::new(reference, slean, &tests, dir.clone())?;

    let program = dir.join("options.lean");
    std::fs::write(&program, PROGRAM).map_err(|e| format!("{}: {e}", program.display()))?;
    let said = dir.join("options.txt");
    let spec = reference.spec("lean", &dir).arg(&program);
    process::run_checked(&spec, &said, "asking for Lean's options")?;
    let said = std::fs::read_to_string(&said).map_err(|e| format!("{}: {e}", said.display()))?;
    let is_asked = |s: &Setting| !LEFT_OUT.iter().any(|begins| s.name.starts_with(begins));
    let is_drawn = |s: &Setting| {
        let is = |l: &Listed| !l.is_drawn && l.options[0].split('=').next() == Some(&s.name);
        !list.iter().any(is)
    };
    let settings = said.lines().filter_map(Setting::of).filter(is_asked);
    let settings: Vec<Setting> = settings.collect();
    let one_by_one: Vec<(String, Vec<String>)> = MADE
        .iter()
        .filter(|(file, _)| file.contains(&opts.filter))
        .flat_map(|(file, _)| {
            let all = settings.iter().flat_map(Setting::all);
            all.map(|option| (file.to_string(), vec![option]))
        })
        .collect();
    let n_asked = settings.len();
    let settings = settings.into_iter().filter(is_drawn);
    let (backward, others): (Vec<Setting>, Vec<Setting>) = settings.partition(Setting::is_backward);
    let not_drawn = n_asked - backward.len() - others.len();
    if backward.len() < 20 || others.len() < 150 {
        return Err(format!(
            "options: stock Lean has {} `backward` options and {} others: too few to be all",
            backward.len(),
            others.len()
        ));
    }

    // (the tests that differ without an option, or whose answer nobody can compare, are `oracle lean-tests`' own)
    let known = [crate::deferred::LIST, crate::differences::LIST].map(crate::deferred::parse);
    let is_known = |name: &str| {
        let id = ("lean-tests".to_string(), format!("tests/elab/{name}"));
        known.iter().any(|list| list.contains_key(&id))
            || tests.join(format!("{name}.out.ignored")).exists()
    };
    let names = lean_files(&tests)?.into_iter();
    let names = names.filter(|n| n.contains(&opts.filter) && !is_known(n));
    let asked: Vec<(String, Vec<String>)> = (names.enumerate())
        .map(|(i, name)| {
            let mut rng = Random::of_case(opts.seed, i as u64);
            (name, drawn(&mut rng, &backward, &others))
        })
        .collect();
    crate::run::some_are_asked("file", asked.len() + one_by_one.len(), &opts.filter)?;
    /// Why a file is asked.
    #[derive(Clone, Copy, PartialEq)]
    enum Why {
        /// With what was drawn for it.
        Drawn,
        /// It's on the list.
        Listed,
        /// It's one of [`MADE`].
        Made,
    }
    let as_it_is: BTreeMap<&str, Answer> = MADE
        .iter()
        .filter(|(file, _)| file.contains(&opts.filter))
        .map(|(file, _)| Ok((*file, sides.ask(false, file, &[])?)))
        .collect::<Result<_, String>>()?;
    let listed = list.iter().filter(|l| l.file.contains(&opts.filter));
    let jobs = (asked.iter()).map(|(file, options)| (file, options, Why::Drawn));
    let jobs = jobs.chain(listed.map(|l| (&l.file, &l.options, Why::Listed)));
    let jobs = jobs.chain((one_by_one.iter()).map(|(file, o)| (file, o, Why::Made)));
    // (what's listed or made is asked whatever the random numbers are, and a list can change once somebody has seen what they found)
    let mut key = KeyBuilder::new("options");
    for (file, options) in &asked {
        let text = sides.dir.join(side(false)).join(file);
        key.str(file).str(&options.join(" ")).file(&text)?;
    }
    let mut cases = Cases::new(key.finish());
    let size = |name: &str| {
        sides
            .dir
            .join(side(false))
            .join(name)
            .metadata()
            .map_or(0, |m| m.len())
    };
    let job = |item: (&String, &Vec<String>, Why)| Job {
        cost: size(item.0) as f64,
        serial: false,
        long: false,
        item: (item.0.clone(), item.1.clone(), item.2),
    };
    /// What became of a file.
    enum Became {
        Same,
        /// It says something else than without its options, which one in ten is asked for.
        Changed(bool),
        /// One of [`MADE`] says something else with this option.
        Shows(String),
        /// It was the same only when it was asked again.
        Wavers(String),
        Unanswered(String),
        Found(Find),
        /// It is on the list, and is the same.
        Gone(String),
    }
    let n = AtomicUsize::new(0);
    let one = |(file, options, why): &(String, Vec<String>, Why)| {
        let with_options = || format!("{file} {}", options.join(" "));
        let case = || match why {
            Why::Drawn => file.clone(),
            Why::Listed | Why::Made => with_options(),
        };
        Ok::<_, String>(match sides.compare(file, options)? {
            Asked::Unanswered => Became::Unanswered(case()),
            Asked::Same(_) | Asked::SameWhenAskedAgain if *why == Why::Listed => {
                Became::Gone(with_options())
            }
            Asked::SameWhenAskedAgain => Became::Wavers(with_options()),
            Asked::Same(stock) if *why == Why::Made => match stock.is(&as_it_is[file.as_str()]) {
                true => Became::Same,
                false => Became::Shows(options[0].split('=').next().unwrap_or_default().into()),
            },
            Asked::Same(stock) if n.fetch_add(1, Ordering::Relaxed) % 10 == 0 => {
                Became::Changed(!stock.is(&sides.ask(false, file, &[])?))
            }
            Asked::Same(_) => Became::Same,
            Asked::Differs(_, slean) if *why == Why::Listed && !slean.is_crash() => Became::Same,
            Asked::Differs(stock, slean) => {
                Became::Found(sides.find(file, case(), options.clone(), (stock, slean))?)
            }
        })
    };
    let became = pool::run("options", jobs.map(job).collect(), opts.jobs, one);
    let (mut finds, mut wrong) = (Vec::new(), Vec::new());
    let (mut looked, mut changed) = (0, 0);
    let (mut shown, mut waver) = (BTreeSet::new(), Vec::new());
    for became in became {
        match became? {
            Became::Same => {}
            Became::Changed(is) => (looked, changed) = (looked + 1, changed + usize::from(is)),
            Became::Shows(option) => {
                shown.insert(option);
            }
            Became::Wavers(what) => waver.push(what),
            Became::Unanswered(case) => {
                let why = "stock Lean doesn't come to its end".to_string();
                cases.left_out.insert(case, why);
            }
            Became::Found(find) => finds.push(find),
            Became::Gone(what) => {
                wrong.push(format!(
                    "{what}: no longer differs, but is in data/options-differences.txt"
                ));
                cases.wrong.insert(what);
            }
        }
    }
    // (While the others run a test can wait longer for something than it gives it time. A difference that's left once nothing else runs is
    // one; what's gone by then is named, as it may be one that comes and goes.)
    let mut still = Vec::new();
    for find in finds {
        if find.is_crash {
            still.push(find);
            continue;
        }
        match sides.compare(&find.file, &find.options)? {
            Asked::Same(_) | Asked::SameWhenAskedAgain => {
                waver.push(format!("{} {}", find.file, find.options.join(" ")));
            }
            Asked::Differs(..) | Asked::Unanswered => still.push(find),
        }
    }
    let finds = still;
    fetch::remove_tree(&dir)?;
    let (known, new) = judged(&finds, &list);
    wrong.extend(new);
    let new = finds.iter().filter(|f| !f.is_known(&list));
    cases.wrong.extend(new.map(|f| f.case.clone()));
    println!("{}", cases.line());
    let unanswered = cases.left_out.len();
    let waver = match waver.len() {
        0 => String::new(),
        n => format!(
            "; {n} were the same only when they were asked again ({})",
            waver[..n.min(SHOWN)].join(", ")
        ),
    };
    let summary = format!(
        "options: {} files of {}, with {} options set otherwise ({} of the {looked} looked at say something else by them), seed {}, and {} \
         made for it with each of {n_asked} options ({} show there; {not_drawn} are asked there and by the list alone): {} differ as is \
         known, {unanswered} aren't answered by stock Lean{waver}",
        asked.len(),
        reference.name(),
        asked
            .iter()
            .map(|(_, options)| options.len())
            .sum::<usize>(),
        changed,
        opts.seed,
        as_it_is.len(),
        shown.len(),
        known,
    );
    // (of one file in ten that's looked at 27 to 42 of 336 say something else)
    let few = asked.len() < 3000 || changed * 25 < looked || shown.len() < SHOW;
    if opts.filter.is_empty() && few {
        return Err(format!("{summary}: too few"));
    }
    if wrong.is_empty() {
        return Ok(summary);
    }
    let more = match wrong.len().saturating_sub(SHOWN) {
        0 => String::new(),
        n => format!("\n… and {n} more"),
    };
    let first = wrong[..wrong.len().min(SHOWN)].join("\n");
    Err(format!(
        "{summary}; {} differ otherwise:\n{first}{more}",
        wrong.len()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAID: &str =
        "backward.a\tBool\ttrue\nbackward.b\tNat\t0\nx.c\tBool\tfalse\nx.d\tNat\t7\nx.e\tString\t";

    fn settings() -> (Vec<Setting>, Vec<Setting>) {
        SAID.lines()
            .filter_map(Setting::of)
            .partition(Setting::is_backward)
    }

    fn words(text: &str) -> Vec<String> {
        text.split(' ').map(str::to_string).collect()
    }

    /// spec 040 FR127: an option gets other values than its own, and one that is neither a switch nor a number none.
    #[test]
    fn an_option_gets_another_value() {
        let (backward, others) = settings();
        let of = |s: &Setting| format!("{}: {}", s.name, s.values.join(" "));
        let all: Vec<String> = backward.iter().chain(&others).map(of).collect();
        let is = [
            "backward.a: false",
            "backward.b: 1",
            "x.c: true",
            "x.d: 0 1 3 15",
        ];
        assert_eq!(all, is);
    }

    /// spec 040 FR127: every file of data/options is asked, by a name that no test of Lean's has, with every value of every option.
    #[test]
    fn the_files_made_for_it_are_asked_with_every_value() {
        let (backward, others) = settings();
        let all: Vec<String> = backward
            .iter()
            .chain(&others)
            .flat_map(Setting::all)
            .collect();
        let is = "backward.a=false backward.b=1 x.c=true x.d=0 x.d=1 x.d=3 x.d=15";
        assert_eq!(all, words(is));
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("data")
            .join("options");
        let there = lean_files(&dir).unwrap().into_iter();
        let there: Vec<String> = there.map(|name| format!("made_{name}")).collect();
        assert_eq!(there, MADE.map(|(name, _)| name));
        for listed in parse_list(LIST).unwrap() {
            let is_made = MADE.iter().any(|(name, _)| *name == listed.file);
            assert_eq!(is_made, listed.file.starts_with("made_"), "{}", listed.file);
        }
    }

    /// spec 040 FR127: a file gets one option or more, each once and the same ones by the same number, and `backward.…` ones as often as
    /// others.
    #[test]
    fn a_number_says_which_options_a_file_gets() {
        let (backward, others) = settings();
        let of = |seed, i| drawn(&mut Random::of_case(seed, i), &backward, &others);
        let all: Vec<Vec<String>> = (0..400).map(|i| of(1, i)).collect();
        assert_eq!(all, (0..400).map(|i| of(1, i)).collect::<Vec<_>>());
        assert_ne!(all, (0..400).map(|i| of(2, i)).collect::<Vec<_>>());
        let name = |option: &String| option.split('=').next().unwrap().to_string();
        for options in &all {
            let names: BTreeSet<String> = options.iter().map(name).collect();
            assert!(
                !options.is_empty() && names.len() == options.len(),
                "{options:?}"
            );
        }
        let with = |what: &str| {
            let has = |options: &&Vec<String>| options.iter().any(|o| o.starts_with(what));
            all.iter().filter(has).count()
        };
        let (backward, others) = (with("backward."), with("x."));
        assert!(backward.abs_diff(others) < 60, "{backward} {others}");
    }

    /// spec 040 FR127: what's asked again until none can go are the options that a difference needs, also where it needs two together.
    #[test]
    fn only_the_options_that_a_difference_needs_are_named() {
        let differs = |options: &[String]| {
            let has = |o: &str| options.iter().any(|x| x == o);
            Ok(((has("b=1") && has("d=1")) || has("never=1")).then_some(options.len()))
        };
        let found = fewest(words("a=1 b=1 c=1 d=1 e=1"), 5, differs).unwrap();
        assert_eq!(found, (words("b=1 d=1"), 2));
        // (one that differs without any option)
        let always = |options: &[String]| Ok(Some(options.len()));
        assert_eq!(fewest(words("a=1 b=1"), 2, always).unwrap(), (vec![], 0));
    }

    /// spec 040 FR127: a file that says now this, now that is the same once one side has said what the other has; what each says twice, and the other
    /// doesn't, is a difference, after two times.
    #[test]
    fn a_file_that_wavers_is_asked_again() {
        // (each side's answers, one after the other and then from the first one on: how it ends, and how often it was asked)
        let end = |stock: &[&str], slean: &[&str]| {
            let mut n = 0;
            let asked = ask_both(|of_slean| {
                let of = if of_slean { slean } else { stock };
                let said = of[n / 2 % of.len()].to_string();
                n += 1;
                let exit = match said.as_str() {
                    "crash" => Exit::Signal(11),
                    _ => Exit::Code(0),
                };
                Ok(Answer { exit, said })
            });
            let how = match asked.unwrap() {
                Asked::Same(_) => "same",
                Asked::SameWhenAskedAgain => "same when asked again",
                Asked::Unanswered => "unanswered",
                Asked::Differs(..) => "differs",
            };
            (how, n)
        };
        assert_eq!(end(&["a"], &["a"]), ("same", 2));
        assert_eq!(end(&["a"], &["b"]), ("differs", 4));
        assert_eq!(end(&["a", "b"], &["b", "c"]), ("same when asked again", 4));
        assert_eq!(
            end(&["a", "b", "c"], &["d", "e", "f", "g", "a"]),
            ("same when asked again", 10)
        );
        // (as `impossibleTactic.lean` was said to differ on Dec 26 2026: another answer the second time, too)
        assert_eq!(end(&["a"], &["b", "c", "a"]), ("same when asked again", 6));
        assert_eq!(end(&["a"], &["b", "c"]), ("differs", 2 * ASKED));
        assert_eq!(end(&["crash"], &["a"]), ("unanswered", 1));
        // (a crash of slean's isn't excused by a right answer, before or behind it)
        assert_eq!(end(&["a"], &["crash", "a"]), ("differs", 2));
        assert_eq!(end(&["a", "b"], &["c", "crash", "a"]), ("differs", 4));
    }

    /// spec 040 FR127 (positive control): a file that differs fails the run, and says with which options; one that the list has with just
    /// these doesn't, nor one that's the same where heartbeats have no limit.
    #[test]
    fn a_difference_is_wrong_unless_it_is_known() {
        let find = |options: &str, by_heartbeats| Find {
            file: "f.lean".into(),
            options: words(options),
            how: "- 1\n+ 2\n".into(),
            by_heartbeats,
            case: "f.lean".into(),
            is_crash: false,
        };
        let list =
            parse_list("# why\nf.lean b=1 a=2  # as DIFFERENCES.md says\n~g.lean c=1  # so\n")
                .unwrap();
        assert_eq!(judged(&[find("a=2 b=1", false)], &list), (1, vec![]));
        assert_eq!(judged(&[find("a=2", true)], &list), (1, vec![]));
        // (nothing excuses a crash)
        let crash = |options, by_heartbeats| Find {
            is_crash: true,
            ..find(options, by_heartbeats)
        };
        let crashes = [crash("a=2 b=1", false), crash("a=2", true)];
        assert_eq!(judged(&crashes, &list).1.len(), 2);
        let (known, wrong) = judged(&[find("a=2", false)], &list);
        let is = "lean -DmaxErrors=0 -Da=2 f.lean (- stock Lean, + slean):\n  - 1\n  + 2";
        assert_eq!((known, wrong), (0, vec![is.to_string()]));
        assert!(!list[1].is_drawn && list[1].file == "g.lean");
        for bad in [
            "f.lean a=1\n",
            "f.lean  # why\n",
            "f.lean a  # why\n",
            "~f.lean a=1 b=1  # why\n",
        ] {
            assert!(parse_list(bad).is_err(), "{bad}");
        }
        assert!(!parse_list(LIST).unwrap().is_empty());
    }

    /// spec 040 FR127: the numbers that a file has of a run without options, in a docstring of `#guard_msgs` and as its limits, go without
    /// anything moving.
    #[test]
    fn numbers_of_another_run_are_taken_out_of_a_file() {
        let doc = "/-- info: ?m.12 -/\n#guard_msgs in\n#check f\n/-- `?m.x` -/\n#guard_msgs(info) in\n#check g\n";
        let without = doc.replacen("/--", "/- ", 1);
        assert_eq!(without_numbered_guards(doc), without);
        let own = "/-- ?m.1 -/\ndef a := 1\n#guard_msgs in\n#eval a\n";
        assert_eq!(without_numbered_guards(own), own);
        let limits = "set_option maxHeartbeats 200000 in\nset_option synthInstance.maxHeartbeats 40 in\n#print maxHeartbeats";
        let none = "set_option maxHeartbeats 000000 in\nset_option synthInstance.maxHeartbeats 00 in\n#print maxHeartbeats";
        assert_eq!(without_limits(limits), none);
    }
}
