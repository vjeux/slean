//! `cargo xtask oracle calls` (spec 040 FR105): the core library's functions, called on edge values.
//!
//! slean answers many of the library's functions with Rust in place of the Lean definition. A function
//! that gives a value when it gives up (a number past 64 bits read as 0) makes `native_decide` prove
//! what is false. `data/calls.lean` runs with each side's `lean` and calls each definition of `Init`
//! and `Std` whose arguments it can build and whose result is plain data, on the values where a
//! machine number, an index or a decoder ends. Both sides make the same calls: every one that stock
//! Lean answers must have the same answer.
//!
//! A call that ends stock Lean's process, or does not come back in [`PATIENCE`], says nothing and is
//! not made by slean (a list of 2^63 elements ends both). One that ends slean's process where stock
//! Lean answers is a difference. The process is started again after such a call, at the next one.
//!
//! `data/calls-differences.txt` lists the functions that differ, below the reason each has; one that no
//! longer does fails a whole run.
//!
//! `cargo xtask oracle ports` ([`check_ports`], spec 040 FR126) asks without stock Lean: each function that slean has
//! in Rust, beside the code that Lean compiled its definition to.

use crate::hash::KeyBuilder;
use crate::pool::{self, Job};
use crate::process::{self, Spec};
use crate::slean::Slean;
use crate::toolchain::{self, Reference};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufRead;
use std::path::Path;
use std::sync::mpsc::RecvTimeoutError;
use std::time::{Duration, Instant};

mod ports;
pub use ports::check_ports;

const PROGRAM: Program<'_> = Program {
    files: &[("Calls.lean", include_str!("../data/calls.lean"))],
    steps: &[&["lean", "Calls.lean", "-o", "Calls.olean"]],
    run: "run_cmd Calls.run\n",
};

/// What runs it, in an environment with `modules` in it: the program is compiled once a side, not at
/// each start.
fn main_file(modules: &str, run: &str) -> String {
    let mut roots: Vec<&str> = modules
        .split(',')
        .filter_map(|m| m.split('.').next())
        .collect();
    roots.retain(|r| !["Init", "Std", "Lean"].contains(r));
    roots.sort_unstable();
    roots.dedup();
    let more: String = roots.iter().map(|r| format!("import {r}\n")).collect();
    format!(
        "import Calls\n{more}set_option maxHeartbeats 0\nset_option synthInstance.maxHeartbeats 0\nset_option maxRecDepth 4096\nopen Lean Std\n{run}"
    )
}

/// The functions that differ, by reason.
const LIST: Tracked = Tracked {
    file: "data/calls-differences.txt",
    text: include_str!("../data/calls-differences.txt"),
};

/// A tracked list and where it is.
struct Tracked {
    file: &'static str,
    text: &'static str,
}

/// What a call may take: stock Lean's answers come at once, or after 2^31 steps, never.
const PATIENCE: Limits = Limits {
    time: Duration::from_secs(1),
    memory_kb: 1536 * 1024,
};

/// How long the start may take (the program elaborated, the library imported).
const START: Duration = Duration::from_secs(300);

/// The same for slean, over a call stock Lean answered: a busy machine is no difference, nor is twice
/// the memory.
const SLACK: Limits = Limits {
    time: Duration::from_secs(5),
    memory_kb: 2 * PATIENCE.memory_kb,
};

/// How often a program's memory is looked at.
const LOOK: Duration = Duration::from_millis(50);

/// How many functions a process calls at most ([`processes`]).
const CHUNK: usize = 10;

/// After how many calls that end the process, or never come back, a function's other calls are not made.
const ENDS: usize = 3;

/// How many reasons for leaving functions out a run shows.
const REASONS: usize = 30;

/// How many differences a failure shows.
const SHOWN: usize = 40;

/// What a call may take before its process is ended: a value written by hand can ask for more steps than
/// there is time for, or more memory than the machine has.
#[derive(Clone, Copy)]
struct Limits {
    time: Duration,
    /// The program's own memory (KiB): files it maps don't count.
    memory_kb: u64,
}

/// What to call.
pub struct Options {
    /// The modules below which the functions are (`Init,Std`).
    pub modules: String,
    /// Only the functions whose name holds this.
    pub filter: String,
    /// The type every type parameter is, a run each.
    pub types: Vec<String>,
    /// How many calls a function gets, for each type.
    pub calls: usize,
    /// Which arguments the calls take.
    pub seed: u64,
    pub jobs: crate::room::AtOnce,
    /// Stock Lean's side made again.
    pub rerun: bool,
    /// The standard run: every function, its usual calls. Only it can say that a listed function no
    /// longer differs.
    pub whole: bool,
    /// `oracle ports`: this one call alone, `[TYPE] FUNCTION #N` as a difference names it, by many programs.
    pub call: Option<String>,
}

/// What a side says of a call.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Said {
    Answer(String),
    /// The process ended.
    Ended,
    /// The same, at this place in slean's sources, which its report names.
    EndedAt(String),
    /// No answer in time.
    Silent,
    /// Another one the next time: an address, the time, which of two tasks was done first.
    Varies,
}

/// What a side says of the functions of a run: each call's arguments and answer, and why a function
/// was left out.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Side {
    calls: BTreeMap<(String, usize), (String, Said)>,
    left_out: BTreeMap<String, String>,
}

/// A line of the program's.
enum Line<'a> {
    Planned(usize),
    Function(usize, &'a str),
    LeftOut(&'a str),
    Call(usize, &'a str),
    /// What Lean's code of the function says, before the function itself is asked.
    Code(usize, &'a str),
    Answer(usize, &'a str),
    /// Both say the same.
    Same,
    /// Lean's code itself says something else the second time.
    Varies(usize, &'a str),
    /// Something in an answer isn't shown.
    InPart(&'a str),
    /// The function is called by a way that's written down for it.
    ByAWay,
    End,
}

fn parse(l: &str) -> Option<Line<'_>> {
    if l == "." {
        return Some(Line::End);
    }
    let (n, rest) = l.get(2..)?.split_once('\t')?;
    let n = n.parse().ok()?;
    match l.get(..2)? {
        "= " => Some(Line::Function(n, rest)),
        "! " => Some(Line::LeftOut(rest)),
        "> " => Some(Line::Call(n, rest)),
        ": " => Some(Line::Code(n, rest)),
        "< " => Some(Line::Answer(n, rest)),
        "+ " => Some(Line::Same),
        "* " => Some(Line::Varies(n, rest)),
        "? " => Some(Line::InPart(rest)),
        "$ " => Some(Line::ByAWay),
        "@ " => Some(Line::Planned(n)),
        _ => None,
    }
}

/// Where a run of the program is.
#[derive(Default)]
struct Reader {
    side: Side,
    /// Where both sides are asked by one program (`oracle ports`): what Lean's code of the functions says.
    code: Side,
    /// And what it said first of a call that it says something else of the next time.
    said_first: BTreeMap<(String, usize), String>,
    /// How many calls of a function have two answers that are the same and weren't written.
    same: BTreeMap<String, usize>,
    /// How many calls a function with parameters is to get.
    planned: BTreeMap<String, usize>,
    /// What of a function's answers isn't shown.
    in_part: BTreeMap<String, BTreeSet<String>>,
    /// The functions that are called by ways that are written down for them.
    by_a_way: BTreeSet<String>,
    /// The function it is at: its index in the list and its name.
    at: Option<(usize, String)>,
    /// The call it has begun.
    open: Option<usize>,
}

impl Reader {
    /// Takes a line; whether it was the last.
    fn line(&mut self, l: &str) -> bool {
        match parse(l) {
            Some(Line::End) => return true,
            Some(Line::Function(i, n)) => {
                self.at = Some((i, n.to_string()));
                self.open = None;
            }
            Some(Line::LeftOut(why)) => {
                if let Some((_, f)) = self.at.clone() {
                    self.leave_out(&f, why);
                }
            }
            Some(Line::Call(c, args)) => {
                if let Some((_, f)) = &self.at {
                    let key = (f.clone(), c);
                    let said = (args.to_string(), Said::Ended);
                    self.code.calls.insert(key.clone(), said.clone());
                    self.side.calls.insert(key, said);
                    self.open = Some(c);
                }
            }
            Some(Line::Code(c, a)) => {
                if let Some((_, f)) = &self.at
                    && let Some(said) = self.code.calls.get_mut(&(f.clone(), c))
                {
                    said.1 = Said::Answer(a.to_string());
                }
            }
            Some(Line::Planned(n)) => {
                if let Some((_, f)) = &self.at {
                    *self.planned.entry(f.clone()).or_default() += n;
                }
            }
            Some(Line::Same) => {
                if let Some((_, f)) = &self.at {
                    *self.same.entry(f.clone()).or_default() += 1;
                }
            }
            Some(Line::Varies(c, args)) => {
                if let Some((_, f)) = &self.at {
                    let (call, said) = ((f.clone(), c), (args.to_string(), Said::Varies));
                    let before = self.code.calls.insert(call.clone(), said);
                    if let Some((_, Said::Answer(a))) = before {
                        self.said_first.insert(call, a);
                    }
                }
            }
            Some(Line::ByAWay) => {
                if let Some((_, f)) = &self.at {
                    self.by_a_way.insert(f.clone());
                }
            }
            Some(Line::InPart(what)) => {
                if let Some((_, f)) = &self.at {
                    let of = self.in_part.entry(what.to_string()).or_default();
                    of.insert(f.clone());
                }
            }
            Some(Line::Answer(c, a)) => {
                if let Some((_, f)) = &self.at {
                    if let Some(said) = self.side.calls.get_mut(&(f.clone(), c)) {
                        said.1 = Said::Answer(a.to_string());
                    }
                    self.open = None;
                }
            }
            None => {}
        }
        false
    }

    /// What another program said of other functions, too.
    fn join(&mut self, other: Reader) {
        for (mine, its) in [(&mut self.side, other.side), (&mut self.code, other.code)] {
            mine.calls.extend(its.calls);
            mine.left_out.extend(its.left_out);
        }
        for (f, n) in other.same {
            *self.same.entry(f).or_default() += n;
        }
        for (what, of) in other.in_part {
            self.in_part.entry(what).or_default().extend(of);
        }
        self.by_a_way.extend(other.by_a_way);
    }

    /// `f` isn't called, or not any more.
    fn leave_out(&mut self, f: &str, why: &str) {
        for side in [&mut self.side, &mut self.code] {
            side.left_out.insert(f.to_string(), why.to_string());
        }
    }

    /// The process ended in the call `c` of `f`, or was late: whoever hadn't answered yet never does.
    fn ended(&mut self, f: &str, c: usize, how: &Said) {
        for side in [&mut self.side, &mut self.code] {
            if let Some((_, said)) = side.calls.get_mut(&(f.to_string(), c))
                && *said == Said::Ended
            {
                *said = how.clone();
            }
        }
    }
}

/// A program: its files, and what makes it of them (tools of the toolchain, each with its arguments).
struct Program<'a> {
    files: &'a [(&'a str, &'a str)],
    steps: &'a [&'a [&'a str]],
    /// The end of the file that runs it.
    run: &'a str,
}

impl Program<'_> {
    fn key(&self, key: &mut KeyBuilder) {
        let files = self.files.iter().map(|(_, text)| text);
        for a in files.chain(self.steps.iter().copied().flatten()) {
            key.str(a);
        }
    }
}

/// `program` made by the toolchain that `id` names and `tool` gives the tools of, in a directory of its own, and the command
/// that runs it.
fn compiled(
    program: &Program<'_>,
    tool: &dyn Fn(&str) -> Spec,
    dir: &Path,
    id: &str,
    modules: &str,
) -> Result<Spec, String> {
    let mut key = KeyBuilder::new("calls-program");
    let main = main_file(modules, program.run);
    program.key(&mut key);
    let own = key.str(&main).str(id).finish().hex()[..24].to_string();
    let own = dir.join(format!("program-{own}"));
    if !own.is_dir() {
        let part = own.with_extension(std::process::id().to_string());
        std::fs::create_dir_all(&part).map_err(|e| format!("{}: {e}", part.display()))?;
        for (name, text) in program.files.iter().chain([&("Main.lean", &main[..])]) {
            let p = part.join(name);
            std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))?;
        }
        for step in program.steps {
            let mut spec = step[1..].iter().fold(tool(step[0]), |s, a| s.arg(*a));
            spec = spec.env("LEAN_NUM_THREADS", "8");
            spec.cwd = part.clone();
            let out = part.join("build.out");
            let o = process::run_split(&spec, &out, &out)?;
            if o.exit.code() != Some(0) {
                let text = process::tail(&out, 20);
                let what = part.join(step[1]);
                return Err(format!("{}: {}: {text}", what.display(), o.exit));
            }
        }
        // (another run may have made it meanwhile)
        let _ = std::fs::rename(&part, &own);
    }
    // (in its directory: the module's name, which generated names hold, is its path)
    let mut run = tool("lean").env("LEAN_PATH", &own).arg("Main.lean");
    run.cwd = own;
    Ok(run)
}

/// The memory of process `pid` that is no mapped file (KiB; Linux).
fn own_memory_kb(pid: u32) -> Option<u64> {
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let line = status.lines().find_map(|l| l.strip_prefix("RssAnon:"))?;
    line.split_whitespace().next()?.parse().ok()
}

/// What a program is to do with its functions: `how` (`run`: the calls of its own side; `whole`: those of both sides, `ports.rs`), for which type, how many calls of
/// each, and by which seed.
#[derive(Clone, Copy)]
struct Asked<'a> {
    how: &'a str,
    ty: &'a str,
    calls: usize,
    seed: u64,
}

/// Which calls to make, each named by its function's index and its number.
#[derive(Clone, Copy)]
enum Calls<'a> {
    But(&'a BTreeSet<(usize, usize)>),
    Only(&'a BTreeSet<(usize, usize)>),
}

/// A program that didn't get to its end: the index of the function that it was at, the call (none: between two), and how: it `ended`, or it was `late` or took too
/// much `memory`.
type Cut = (usize, Option<usize>, &'static str);

/// The functions `names` called, by one program after the other: behind a call that a program ended in, or was late with, the next one goes on. `calls`: which ones to
/// make. `program`: the command that runs a program.
fn call(
    program: &Spec,
    dir: &Path,
    stem: &str,
    asked: Asked<'_>,
    names: &[String],
    calls: Calls<'_>,
    limits: Limits,
) -> Result<(Reader, Vec<Cut>), String> {
    let write = |ext: &str, text: String| -> Result<std::path::PathBuf, String> {
        let p = dir.join(format!("{stem}.{ext}"));
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))?;
        Ok(p)
    };
    let list = write("names", names.join("\n") + "\n")?;
    let skip = write(
        "skip",
        match calls {
            Calls::But(these) => these.iter().map(|(i, c)| format!("{i} {c}\n")).collect(),
            Calls::Only(these) => these
                .iter()
                .map(|(i, c)| format!("only {i} {c}\n"))
                .collect(),
        },
    )?;
    let mut reader = Reader::default();
    let mut cuts: Vec<Cut> = Vec::new();
    let (mut first, mut from) = (0, 0);
    loop {
        let (list, skip) = (list.display(), skip.display());
        let Asked {
            how,
            ty,
            calls,
            seed,
        } = asked;
        let what = format!("{how}\t{list}\t{ty}\t{calls}\t{seed}\t{first}\t{from}\t{skip}");
        let spec = program.clone().env("CALLS", what);
        let mut child = process::spawn_piped(&spec)?;
        let out = child.stdout.take().ok_or("no standard output")?;
        let (tx, rx) = std::sync::mpsc::channel::<String>();
        let reading = slean_base::thread::spawn(move || {
            // What a function prints itself need not be text.
            for l in std::io::BufReader::new(out).split(b'\n') {
                let Ok(l) = l else { break };
                if tx.send(String::from_utf8_lossy(&l).into_owned()).is_err() {
                    break;
                }
            }
        });
        reader.open = None;
        let mut until = Instant::now() + START;
        let mut looked = Instant::now();
        let mut grace = Duration::from_secs(10);
        let ended = loop {
            match rx.recv_timeout(LOOK) {
                Ok(l) if reader.line(&l) => break None,
                Ok(_) => until = Instant::now() + limits.time,
                Err(RecvTimeoutError::Timeout) if Instant::now() > until => {
                    grace = Duration::ZERO;
                    break Some((Said::Silent, "late"));
                }
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => break Some((Said::Ended, "ended")),
            }
            if looked.elapsed() >= LOOK {
                looked = Instant::now();
                if own_memory_kb(child.id()).is_some_and(|kb| kb > limits.memory_kb) {
                    // (as it would end when there is none left)
                    grace = Duration::ZERO;
                    break Some((Said::Ended, "memory"));
                }
            }
        };
        process::end_piped(&mut child, grace);
        let _ = reading.join();
        let Some((ended, how)) = ended else {
            return Ok((reader, cuts));
        };
        let Some((i, f)) = reader.at.clone() else {
            return Err(format!("{}: ended before its first call", spec.display()));
        };
        cuts.push((i, reader.open, how));
        (first, from) = match reader.open {
            Some(c) => {
                reader.ended(&f, c, &ended);
                if cuts.iter().filter(|(of, ..)| *of == i).count() < ENDS {
                    (i, c + 1)
                } else {
                    let why = format!(
                        "given up after {ENDS} calls that ended the process or gave no answer"
                    );
                    reader.leave_out(&f, &why);
                    (i + 1, 0)
                }
            }
            // Between two calls: the arguments of the next, or the function itself, ended it.
            None => {
                let why = "making the function or its arguments ended the process";
                reader.leave_out(&f, why);
                (i + 1, 0)
            }
        };
        if first >= names.len() {
            return Ok((reader, cuts));
        }
    }
}

/// The last line of a side kept as text: without it, the text was cut short.
const WHOLE: &str = "whole";

/// A side as text, for keeping stock Lean's.
fn to_text(side: &Side) -> String {
    let mut out = String::new();
    for ((f, c), (args, said)) in &side.calls {
        let (kind, answer) = match said {
            Said::Answer(a) => ("answer", a.as_str()),
            Said::Ended | Said::EndedAt(_) => ("ended", ""),
            Said::Silent => ("silent", ""),
            Said::Varies => ("varies", ""),
        };
        out.push_str(&format!("{kind}\t{c}\t{f}\t{args}\t{answer}\n"));
    }
    for (f, why) in &side.left_out {
        out.push_str(&format!("out\t0\t{f}\t{why}\t\n"));
    }
    out + WHOLE + "\n"
}

/// The side that [`to_text`] wrote; none if the text is not all of it.
fn of_text(text: &str) -> Option<Side> {
    let mut side = Side::default();
    let lines = text.strip_suffix(&format!("{WHOLE}\n"))?;
    for l in lines.lines() {
        let mut parts = l.splitn(5, '\t');
        let (kind, c, f) = (parts.next()?, parts.next()?, parts.next()?.to_string());
        let (args, answer) = (parts.next()?.to_string(), parts.next()?);
        let said = match kind {
            "answer" => Said::Answer(answer.to_string()),
            "ended" => Said::Ended,
            "silent" => Said::Silent,
            "varies" => Said::Varies,
            "out" => {
                side.left_out.insert(f, args);
                continue;
            }
            _ => return None,
        };
        side.calls.insert((f, c.parse().ok()?), (args, said));
    }
    Some(side)
}

/// Marks the calls that `again`, the same side asked a second time, answers otherwise than `side` or makes with
/// other arguments; whether there is any. A process that ended or gave no answer the second time says nothing
/// against the first answer: the machine may have been busy.
fn varying(side: &mut Side, again: &Side) -> bool {
    let mut any = false;
    for (call, first) in &mut side.calls {
        let second = again.calls.get(call);
        let second = second.filter(|(_, said)| matches!(said, Said::Answer(_)));
        if matches!(first.1, Said::Answer(_)) && second.is_some_and(|s| s != first) {
            first.1 = Said::Varies;
            any = true;
        }
    }
    any
}

/// What slean said in two runs of the same calls: a wrong answer of the first, or one to other arguments, counts,
/// whatever the second says; a process that ended or gave no answer may have had too little of the machine.
fn first_wrong(stock: &Side, first: Side, mut second: Side) -> Side {
    for (call, said) in first.calls {
        if matches!(said.1, Said::Answer(_)) && stock.calls.get(&call) != Some(&said) {
            second.calls.insert(call, said);
        }
    }
    second
}

/// What stock Lean's side says of the functions of a run.
#[derive(Default)]
struct Count {
    /// Those it answers at least one call of.
    called: BTreeSet<String>,
    /// Why it answers none of the others' calls.
    left_out: BTreeMap<String, String>,
    /// How many calls it answers, and how many not or not twice the same.
    answered: usize,
    unanswered: usize,
    /// What answers hold that they do not show, each with the functions that give such an answer.
    in_part: BTreeMap<String, BTreeSet<String>>,
}

/// What `answer` says at its end that it does not show (`⟪not shown: a state; an object⟫`).
fn not_shown(answer: &str) -> impl Iterator<Item = &str> {
    let named = answer
        .strip_suffix('⟫')
        .and_then(|a| a.rsplit_once("⟪not shown: "));
    named.into_iter().flat_map(|(_, what)| what.split("; "))
}

impl Count {
    /// Counts what `stock` says of `names` (again for each type: a function called for one is called).
    fn add(&mut self, names: &[String], stock: &Side) {
        let mut tried = BTreeSet::new();
        for ((f, _), (_, said)) in &stock.calls {
            tried.insert(f);
            if let Said::Answer(a) = said {
                self.answered += 1;
                self.called.insert(f.clone());
                for what in not_shown(a) {
                    let of = self.in_part.entry(what.to_string()).or_default();
                    of.insert(f.clone());
                }
            } else {
                self.unanswered += 1;
            }
        }
        for f in names {
            let why = match stock.left_out.get(f) {
                Some(why) => why,
                None if tried.contains(f) => {
                    "stock Lean answers none of its calls, or not twice the same"
                }
                None => "the program says nothing of it",
            };
            self.left_out.insert(f.clone(), why.to_string());
        }
        self.left_out.retain(|f, _| !self.called.contains(f));
    }
}

/// How the sides differ, by function: a text for each call that stock Lean answers and slean does not
/// answer the same, one it never made among them, whatever the reason.
fn differences(stock: &Side, slean: &Side) -> BTreeMap<String, Vec<String>> {
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for ((f, c), (args, said)) in &stock.calls {
        let Said::Answer(answer) = said else { continue };
        let text = match slean.calls.get(&(f.clone(), *c)) {
            Some((a, Said::Answer(s))) if a == args && s == answer => continue,
            Some((a, _)) if a != args => format!("the arguments are other ones: {a}"),
            Some((_, Said::Answer(s))) => format!("slean: {s}"),
            Some((_, Said::Ended)) => "slean: the process ended".to_string(),
            Some((_, Said::EndedAt(at))) => format!("slean: the process ended at {at}"),
            Some((_, Said::Silent)) => "slean: no answer".to_string(),
            Some((_, Said::Varies)) => "slean: another answer each time".to_string(),
            None => {
                let why = slean.left_out.get(f).map(String::as_str);
                format!(
                    "slean: not called: {}",
                    why.unwrap_or("it says nothing of it")
                )
            }
        };
        out.entry(f.clone())
            .or_default()
            .push(format!("{args}\n    stock: {answer}\n    {text}"));
    }
    out
}

/// The names to call that hold `filter`, and how many other definitions there are, by why they are not called:
/// the lines `# <number>\t<why>`.
fn parse_names(text: &str, filter: &str) -> (Vec<String>, BTreeMap<String, usize>) {
    let mut names = Vec::new();
    let mut others = BTreeMap::new();
    for l in text.lines() {
        match l.strip_prefix("# ").and_then(|l| l.split_once('\t')) {
            Some((n, why)) => {
                *others.entry(why.to_string()).or_default() += n.parse::<usize>().unwrap_or(0);
            }
            None if l.starts_with("- ") => {}
            None if l.contains(filter) => names.push(l.to_string()),
            None => {}
        }
    }
    (names, others)
}

/// What kind of reason `why` is: `no value: Nat` is `no value`. One that names what it is about has none.
fn kind(why: &str) -> &str {
    match why.split_once(": ") {
        Some((kind, _)) => kind,
        None if why.starts_with("Failed to") || why.starts_with("failed to") => "failed to compile",
        None => why,
    }
}

/// The kinds of reasons for which more definitions are left out than `known` says, or that it doesn't
/// have: a type without a value, or a class without an instance, is a hole in the comparison.
fn more_left_out(
    known: &BTreeMap<&str, usize>,
    left_out: &BTreeMap<String, String>,
    others: &BTreeMap<String, usize>,
) -> Vec<String> {
    let mut n: BTreeMap<&str, usize> = BTreeMap::new();
    for (why, k) in others {
        *n.entry(kind(why)).or_default() += k;
    }
    for why in left_out.values() {
        *n.entry(kind(why)).or_default() += 1;
    }
    let more = n
        .into_iter()
        .filter(|(k, n)| known.get(k).is_none_or(|known| n > known));
    more.map(|(k, n)| {
        let known = known.get(k).copied().unwrap_or(0);
        format!("{n} definitions are not called: {k} (data/calls-differences.txt has {known})")
    })
    .collect()
}

/// Why functions were left out: how many for each reason, the most first; `others`: definitions that were not
/// tried, by why.
fn reasons(left_out: &BTreeMap<String, String>, others: &BTreeMap<String, usize>) -> String {
    let mut n: BTreeMap<&str, usize> = others.iter().map(|(w, n)| (w.as_str(), *n)).collect();
    for why in left_out.values() {
        *n.entry(why).or_default() += 1;
    }
    let mut n: Vec<(&str, usize)> = n.into_iter().collect();
    n.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    let rest: usize = n.iter().skip(REASONS).map(|(_, n)| n).sum();
    let mut out = String::from("left out:");
    for (why, n) in n.iter().take(REASONS) {
        out.push_str(&format!("\n  {n:>5}  {why}"));
    }
    if rest > 0 {
        out.push_str(&format!(
            "\n  {rest:>5}  for {} other reasons",
            n.len() - REASONS
        ));
    }
    out
}

/// Which functions' answers are not shown whole: how many for each thing that is not shown, the most first. Another
/// value there would look the same.
fn shown_in_part(in_part: &BTreeMap<String, BTreeSet<String>>) -> String {
    let all: BTreeSet<&String> = in_part.values().flatten().collect();
    let mut n: Vec<(&str, usize)> = in_part
        .iter()
        .map(|(w, of)| (w.as_str(), of.len()))
        .collect();
    n.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    let mut out = format!("shown in part: {} functions", all.len());
    for (what, n) in n.iter().take(REASONS) {
        out.push_str(&format!("\n  {n:>5}  {what}"));
    }
    out
}

/// Why a listed function differs.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Reason<'a> {
    text: &'a str,
    /// It need not differ on every machine and in every run (the number of processors).
    sometimes: bool,
}

/// The tracked list.
#[derive(Debug, Default)]
struct List<'a> {
    /// The functions that differ, each with its reason.
    differ: BTreeMap<&'a str, Reason<'a>>,
    /// The functions that aren't compared, each with its reason.
    unseen: BTreeMap<&'a str, Reason<'a>>,
    /// How many definitions may be left out, by kind of reason ([`kind`]).
    left_out: BTreeMap<&'a str, usize>,
}

/// The names and reasons of the list `text`, which `file` holds. `= <reason>` stands above the names of functions that
/// differ, `~ <reason>` above those that may, `? <reason>` above those that aren't compared; `! <number> <kind>` says
/// how many definitions are not called, and a line that starts with `#` something about the list. A name that isn't
/// said of every version has those behind it for which it is: `A.f @ 4.33.1 4.34.1`.
fn parse_list<'a>(file: &str, text: &'a str) -> Result<List<'a>, String> {
    parse_list_of(file, text, slean_base::lean_release::ANSWERS_AS)
}

/// [`parse_list`] for Lean `version`.
fn parse_list_of<'a>(file: &str, text: &'a str, version: &str) -> Result<List<'a>, String> {
    let bad = |l: &str, why: &str| format!("{file}: {why}: {l:?}");
    let mut out = List::default();
    let mut reason: Option<Reason<'_>> = None;
    let mut unseen = false;
    for l in text.lines().map(str::trim) {
        if l.is_empty() || l.starts_with("# ") {
            continue;
        }
        if let Some((n, kind)) = l.strip_prefix("! ").and_then(|l| l.split_once(' ')) {
            let n = n.parse().map_err(|_| bad(l, "no number"))?;
            out.left_out.insert(kind.trim(), n);
            continue;
        }
        if let Some((mark, r)) = ["= ", "~ ", "? "]
            .iter()
            .find_map(|mark| Some((*mark, l.strip_prefix(mark)?.trim())))
        {
            let sometimes = mark == "~ ";
            unseen = mark == "? ";
            reason = Some(Reason { text: r, sometimes }).filter(|_| !r.is_empty());
            continue;
        }
        let r = reason.clone().ok_or_else(|| bad(l, "no reason"))?;
        let (l, of) = l.split_once(" @ ").unwrap_or((l, version));
        if !of.split(' ').any(|v| v == version) {
            continue;
        }
        let (into, other) = if unseen {
            (&mut out.unseen, &out.differ)
        } else {
            (&mut out.differ, &out.unseen)
        };
        if other.contains_key(l) || into.insert(l, r).is_some() {
            return Err(bad(l, "listed twice"));
        }
    }
    Ok(out)
}

/// How many of the listed functions differ, by reason: the most first.
fn listed_reasons(
    allowed: &BTreeMap<&str, Reason<'_>>,
    wrong: &BTreeMap<String, Vec<String>>,
) -> String {
    let mut n: BTreeMap<&str, usize> = BTreeMap::new();
    for r in wrong.keys().filter_map(|f| allowed.get(f.as_str())) {
        *n.entry(r.text).or_default() += 1;
    }
    let mut n: Vec<(&str, usize)> = n.into_iter().collect();
    n.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    let lines = n.iter().map(|(why, n)| format!("\n  {n:>5}  {why}"));
    format!("listed as different:{}", lines.collect::<String>())
}

/// A run of a toolchain's program as these checks make it.
fn quiet(s: Spec) -> Spec {
    s.env("LEAN_BACKTRACE", "0").env("LEAN_NUM_THREADS", "2")
}

/// The program `tool` of slean's toolchain.
fn sleans(slean: &Slean, tool: &str, dir: &Path) -> Spec {
    let bin = slean.bin.with_file_name(tool);
    quiet(slean.apply(toolchain::clean_env(Spec::new(bin, dir))))
}

/// What `program` lists of the definitions below `modules`, kept in `list`.
fn listed(program: &Spec, list: &Path, modules: &str, rerun: bool) -> Result<String, String> {
    if !list.is_file() || rerun {
        let part = list.with_extension("part");
        let spec = (program.clone()).env("CALLS", format!("list\t{modules}"));
        let o = process::run_split(&spec, &part, &list.with_extension("err"))?;
        if o.exit.code() != Some(0) {
            return Err(format!(
                "listing the library's functions: {}: {}",
                o.exit,
                process::tail(&list.with_extension("err"), 20)
            ));
        }
        std::fs::rename(&part, list).map_err(|e| format!("{}: {e}", list.display()))?;
    }
    std::fs::read_to_string(list).map_err(|e| format!("{}: {e}", list.display()))
}

/// The functions of `names` in their order, those together that one process calls. One that's listed as different has a process of its own: a fault that
/// isn't slean's may have harmed the process that had it, whose later answers are nobody's then. (On Dec 25, 2026 the function behind such a one, whose
/// whole work is to give its argument back, gave another text, and the same when it was asked again.)
fn processes<'a>(names: &'a [String], listed: &BTreeMap<&str, Reason<'_>>) -> Vec<&'a [String]> {
    let is_listed = |n: &String| listed.contains_key(n.as_str());
    let together = names.chunk_by(|a, b| !is_listed(a) && !is_listed(b));
    together.flat_map(|c| c.chunks(CHUNK)).collect()
}

/// Calls the library's functions on both sides and compares the answers: a summary, or the
/// differences. Stock Lean's side is kept under `work` for the next run (`rerun`: made again).
pub fn check(
    reference: &Reference,
    slean: &Slean,
    work: &Path,
    opts: &Options,
) -> Result<String, String> {
    let started = Instant::now();
    // (stock Lean in slean's place agrees with itself; `Reference::locate` keeps slean out of stock's)
    if !slean.traces {
        return Err(format!(
            "{} is not slean (it does not know --slean-version): nothing was compared",
            slean.bin.display()
        ));
    }
    let known = parse_list(LIST.file, LIST.text)?;
    let allowed = &known.differ;
    let dir = work.join("calls");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let modules = &opts.modules;
    let stocks = |tool: &str| quiet(reference.spec(tool, &dir));
    let stock_program = compiled(&PROGRAM, &stocks, &dir, &reference.githash, modules)?;
    let ours = |tool: &str| sleans(slean, tool, &dir);
    let slean_program = compiled(&PROGRAM, &ours, &dir, &slean.id.hex(), modules)?;

    let key = |what: &str, more: &[&str]| -> String {
        let mut k = KeyBuilder::new(what);
        PROGRAM.key(&mut k);
        k.str(&reference.githash).str(&opts.modules);
        for m in more {
            k.str(m);
        }
        k.finish().hex()[..24].to_string()
    };
    let list = dir.join(format!("names-{}.txt", key("calls-list", &[])));
    let listed = listed(&stock_program, &list, modules, opts.rerun)?;
    let (names, not_called) = parse_names(&listed, &opts.filter);
    crate::run::some_are_asked(
        "function (a module's name is no part of its own)",
        names.len(),
        &opts.filter,
    )?;

    let processes = processes(&names, allowed);
    let jobs: Vec<Job<(&str, &[String])>> = opts
        .types
        .iter()
        .flat_map(|ty| {
            processes.iter().map(move |c| Job {
                item: (ty.as_str(), *c),
                cost: 1.0,
                serial: false,
                long: false,
            })
        })
        .collect();
    let sides = pool::run("calls", jobs, opts.jobs, |&(ty, names)| {
        let (calls, seed) = (opts.calls.to_string(), opts.seed.to_string());
        let id = key("calls", &[ty, &calls, &seed, &names.join("\n")]);
        let kept = dir.join(format!("stock-{id}.txt"));
        // (its own names: another run may be in the same directory)
        let stem = |side: &str| format!("{ty}-{id}-{side}");
        let keep = |s: &Side| {
            let part = kept.with_extension(std::process::id().to_string());
            std::fs::write(&part, to_text(s))
                .and_then(|()| std::fs::rename(&part, &kept))
                .map_err(|e| format!("{}: {e}", kept.display()))
        };
        let index = |f: &str| names.iter().position(|n| n == f);
        let unanswered = |s: &Side| -> BTreeSet<(usize, usize)> {
            let calls = s.calls.iter();
            calls
                .filter(|(_, (_, said))| !matches!(said, Said::Answer(_)))
                .filter_map(|((f, c), _)| Some((index(f)?, *c)))
                .collect()
        };
        let asked = Asked {
            how: "run",
            ty,
            calls: opts.calls,
            seed: opts.seed,
        };
        let ask = |program, side, skip: &BTreeSet<_>, limits| -> Result<Side, String> {
            let calls = Calls::But(skip);
            Ok(
                call(program, &dir, &stem(side), asked, names, calls, limits)?
                    .0
                    .side,
            )
        };
        let ask_stock = |skip: &BTreeSet<_>| ask(&stock_program, "stock", skip, PATIENCE);
        let ask_slean =
            |stock: &Side, limits| ask(&slean_program, "slean", &unanswered(stock), limits);
        let kept_side = std::fs::read_to_string(&kept)
            .ok()
            .and_then(|t| of_text(&t));
        let mut stock = match kept_side {
            Some(s) if !opts.rerun => s,
            _ => {
                let s = ask_stock(&BTreeSet::new())?;
                keep(&s)?;
                s
            }
        };
        let mut ours = ask_slean(&stock, SLACK)?;
        if !differences(&stock, &ours).is_empty() {
            // Both asked again. What stock Lean itself says otherwise is not compared, and slean gets longer: a
            // loaded machine is no answer.
            let again = ask_stock(&unanswered(&stock))?;
            if varying(&mut stock, &again) {
                keep(&stock)?;
            }
            let time = 12 * SLACK.time;
            ours = first_wrong(&stock, ours, ask_slean(&stock, Limits { time, ..SLACK })?);
        }
        // (named at once: a run cut short has said what it found)
        for f in differences(&stock, &ours).keys() {
            if !allowed.contains_key(f.as_str()) {
                eprintln!("  calls: differs: {f} [{ty}]");
            }
        }
        Ok::<_, String>((ty.to_string(), names, stock, ours))
    });

    let mut count = Count::default();
    let mut wrong: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for side in sides {
        let (ty, names, stock, ours) = side?;
        count.add(names, &stock);
        for (f, texts) in differences(&stock, &ours) {
            let texts = texts.into_iter().map(|t| format!("[{ty}] {t}"));
            wrong.entry(f).or_default().extend(texts);
        }
    }
    let Count {
        called,
        left_out,
        answered,
        unanswered,
        in_part,
    } = count;
    let compared = format!(
        "calls: {} of {} definitions of {} called, {answered} answers compared, {unanswered} calls stock Lean does \
         not answer or not twice the same; {} functions differ, {} of them listed; {} s",
        called.len(),
        called.len() + left_out.len() + not_called.values().sum::<usize>(),
        opts.modules,
        wrong.len(),
        wrong
            .keys()
            .filter(|f| allowed.contains_key(f.as_str()))
            .count(),
        started.elapsed().as_secs(),
    );
    if answered == 0 {
        return Err(format!("{compared}: nothing was compared"));
    }
    let mut text = Vec::new();
    let unlisted = wrong
        .iter()
        .filter(|(f, _)| !allowed.contains_key(f.as_str()));
    for (f, texts) in unlisted {
        text.push(format!(
            "{f}: {} calls differ, the first:\n  {}",
            texts.len(),
            texts[0]
        ));
    }
    if opts.whole {
        text.extend(more_left_out(&known.left_out, &left_out, &not_called));
        for (f, reason) in allowed {
            if !reason.sometimes && called.contains(*f) && !wrong.contains_key(*f) {
                text.push(format!(
                    "{f}: listed in data/calls-differences.txt, but it does not differ"
                ));
            }
        }
        if answered < 100_000 {
            return Err(format!("{compared}: too few for {}", reference.name()));
        }
    }
    // (all of them, for whoever looks into it)
    let all: String = wrong
        .iter()
        .map(|(f, texts)| format!("{f}: {} calls\n  {}\n", texts.len(), texts.join("\n  ")))
        .collect();
    let found = work.join("calls-differences.txt");
    std::fs::write(&found, all).map_err(|e| format!("{}: {e}", found.display()))?;
    let why = format!(
        "{}\n{}\n{}",
        listed_reasons(allowed, &wrong),
        shown_in_part(&in_part),
        reasons(&left_out, &not_called)
    );
    if text.is_empty() {
        return Ok(format!("{compared}\n{why}"));
    }
    let more = text.len().saturating_sub(SHOWN);
    Err(format!(
        "{compared}\nNot as {}'s (all in {}):\n{}{}\n{why}",
        reference.name(),
        found.display(),
        text[..text.len().min(SHOWN)].join("\n"),
        if more > 0 {
            format!("\n… and {more} more")
        } else {
            String::new()
        }
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    const STOCK: &str = "= 0\tA.f\n> 0\tA.f #0 (1)\n< 0\t2\n> 1\tA.f #1 (2)\n< 1\t3\n= 1\tA.g\n! 1\tno value: B\n= 2\tA.h\n> 0\tA.h #0 (9)\n";

    fn side(text: &str) -> Side {
        let mut r = Reader::default();
        for l in text.lines() {
            r.line(l);
        }
        r.side
    }

    /// spec 040 FR42: a text that no function's name holds is an error, and not a run that's right. (Dec 27: `oracle ports` with a module's name
    /// had compared "0 of the library's 0 functions" 17 times, and each run was right.)
    #[test]
    fn a_name_that_no_function_has_is_an_error() {
        let all = "+ 0\tLean.Elab.Mutual.addPreDefsFromUnary\n";
        let asked = |filter: &str| {
            crate::run::some_are_asked("function", parse_names(all, filter).0.len(), filter)
        };
        assert_eq!(asked("addPreDefs"), Ok(()));
        let e = asked("Lean.Elab.PreDefinition.Mutual").unwrap_err();
        assert!(e.contains("nothing was compared"), "{e}");
    }

    /// spec 040 FR105: the same answers are no difference, and a call stock Lean does not answer is
    /// not compared.
    #[test]
    fn the_same_answers_have_no_difference() {
        let stock = side(STOCK);
        assert_eq!(stock.calls.len(), 3);
        assert_eq!(stock.left_out.len(), 1);
        assert_eq!(
            stock.calls[&("A.h".to_string(), 0)].1,
            Said::Ended,
            "begun and never answered"
        );
        assert!(differences(&stock, &stock).is_empty());
        assert!(
            differences(
                &stock,
                &side(&STOCK.replace("A.h #0 (9)", "A.h #0 (9)\n< 0\t1"))
            )
            .is_empty()
        );
    }

    /// spec 040 FR105 (positive controls): another answer, other arguments, a process that ended, a
    /// call without an answer and a function that slean cannot call are each a difference.
    #[test]
    fn a_wrong_answer_of_any_kind_is_a_difference() {
        let stock = side(STOCK);
        let found = |ours: &Side| -> Vec<String> {
            differences(&stock, ours).into_values().flatten().collect()
        };
        for (from, to, says) in [
            ("< 1\t3", "< 1\t4", "slean: 4"),
            ("A.f #1 (2)", "A.f #1 (5)", "other ones"),
            ("< 1\t3\n", "", "the process ended"),
            ("< 1\t3\n", "< 1\t\n", "slean: "),
        ] {
            let d = found(&side(&STOCK.replace(from, to)));
            assert_eq!(d.len(), 1, "{to:?}: {d:?}");
            assert!(d[0].contains(says) && d[0].contains("stock: 3"), "{d:?}");
        }
        let mut silent = stock.clone();
        silent.calls.get_mut(&("A.f".to_string(), 1)).unwrap().1 = Said::Silent;
        assert!(found(&silent)[0].contains("no answer"));
        let out = side(&STOCK.replace(
            "> 0\tA.f #0 (1)\n< 0\t2\n> 1\tA.f #1 (2)\n< 1\t3\n",
            "! 0\tno code\n",
        ));
        assert_eq!(found(&out).len(), 2);
        assert!(found(&out)[0].contains("not called: no code"));
    }

    /// spec 040 FR105: a call that stock Lean answers and slean never makes is a difference: one call, every call of
    /// a function, or all there are.
    #[test]
    fn a_call_never_made_is_a_difference() {
        let stock = side(STOCK);
        let missing = |ours: &Side| -> Vec<(String, usize)> {
            let of = |(f, texts): (String, Vec<String>)| {
                assert!(
                    texts
                        .iter()
                        .all(|t| t.contains("slean: not called: it says nothing"))
                );
                (f, texts.len())
            };
            differences(&stock, ours).into_iter().map(of).collect()
        };
        let one = "> 1\tA.f #1 (2)\n< 1\t3\n";
        assert_eq!(
            missing(&side(&STOCK.replace(one, ""))),
            [("A.f".to_string(), 1)]
        );
        let both = STOCK.find("= 1\tA.g").unwrap();
        assert_eq!(missing(&side(&STOCK[both..])), [("A.f".to_string(), 2)]);
        assert_eq!(missing(&Side::default()), [("A.f".to_string(), 2)]);
    }

    /// spec 040 FR105: what is kept of stock Lean's side is what it said; a text cut short, or empty, is no side.
    #[test]
    fn a_kept_side_is_the_side() {
        let mut stock = side(STOCK);
        stock.calls.get_mut(&("A.f".to_string(), 1)).unwrap().1 = Said::Silent;
        let kept = to_text(&stock);
        assert_eq!(of_text(&kept), Some(stock));
        for (at, _) in kept.char_indices() {
            assert_eq!(of_text(&kept[..at]), None, "cut at {at}");
        }
        assert_eq!(of_text(&to_text(&Side::default())), Some(Side::default()));
    }

    /// spec 040 FR105: a function counts as called when stock Lean answers one of its calls; each other one has a
    /// reason.
    #[test]
    fn a_function_without_an_answer_is_not_called() {
        let mut stock = side(STOCK);
        stock
            .calls
            .insert(("A.i".into(), 0), ("A.i #0".into(), Said::Ended));
        stock
            .left_out
            .insert("A.i".into(), "no way to show: T".into());
        let names = ["A.f", "A.g", "A.h", "A.i", "A.j"].map(str::to_string);
        let mut count = Count::default();
        count.add(&names, &stock);
        assert_eq!(count.called, BTreeSet::from(["A.f".to_string()]));
        assert_eq!((count.answered, count.unanswered), (2, 2));
        let whys: Vec<(&str, &str)> = (count.left_out.iter())
            .map(|(f, w)| (f.as_str(), w.as_str()))
            .collect();
        assert_eq!(
            whys,
            [
                ("A.g", "no value: B"),
                (
                    "A.h",
                    "stock Lean answers none of its calls, or not twice the same"
                ),
                ("A.i", "no way to show: T"),
                ("A.j", "the program says nothing of it"),
            ]
        );
        // For another type it is called.
        count.add(&names[1..2], &side("= 0\tA.g\n> 0\tA.g #0\n< 0\t1\n"));
        assert!(count.called.contains("A.g") && !count.left_out.contains_key("A.g"));
    }

    /// spec 040 FR105: what stock Lean itself says otherwise the next time is not compared.
    #[test]
    fn an_answer_that_varies_is_not_compared() {
        let mut stock = side(STOCK);
        assert!(!varying(&mut stock, &side(STOCK)));
        assert!(varying(
            &mut stock,
            &side(&STOCK.replace("< 1\t3", "< 1\t4"))
        ));
        assert_eq!(stock.calls[&("A.f".to_string(), 1)].1, Said::Varies);
        assert!(differences(&stock, &side(&STOCK.replace("< 1\t3", "< 1\t5"))).is_empty());
        assert_eq!(of_text(&to_text(&stock)), Some(stock));
        // Other arguments vary too.
        let mut stock = side(STOCK);
        assert!(varying(
            &mut stock,
            &side(&STOCK.replace("#1 (2)", "#1 (7)"))
        ));
    }

    /// spec 040 FR105: stock Lean's answer stands when its process ends the second time or gives no answer in
    /// time, so slean's wrong one counts.
    #[test]
    fn a_late_second_answer_does_not_excuse_a_wrong_one() {
        let mut stock = side(STOCK);
        let ended = side(&STOCK.replace("< 1\t3\n", ""));
        let mut silent = ended.clone();
        silent.calls.get_mut(&("A.f".to_string(), 1)).unwrap().1 = Said::Silent;
        for again in [ended, silent, Side::default()] {
            assert!(!varying(&mut stock, &again));
        }
        let wrong = side(&STOCK.replace("< 1\t3", "< 1\t4"));
        assert_eq!(differences(&stock, &wrong).len(), 1);
    }

    /// spec 040 FR105: a wrong answer counts though the next one is right, and a process that ended does not when
    /// it answers the next time.
    #[test]
    fn a_wrong_answer_counts_once_given() {
        let stock = side(STOCK);
        let wrong = side(&STOCK.replace("< 1\t3", "< 1\t4"));
        let ended = side(&STOCK.replace("< 1\t3\n", ""));
        assert_eq!(differences(&stock, &ended).len(), 1);
        let counted = |first: Side, second: Side| {
            differences(&stock, &first_wrong(&stock, first, second)).len()
        };
        assert_eq!(counted(wrong.clone(), side(STOCK)), 1);
        assert_eq!(counted(ended.clone(), side(STOCK)), 0);
        assert_eq!(counted(ended.clone(), ended.clone()), 1);
        assert_eq!(counted(ended, wrong), 1);
        let other_args = side(&STOCK.replace("#1 (2)", "#1 (7)"));
        assert_eq!(counted(other_args, side(STOCK)), 1);
    }

    /// spec 040 FR105: a function with an answer that is not shown whole is counted, by what is not shown; what a text
    /// in an answer says is no such mark.
    #[test]
    fn an_answer_shown_in_part_is_counted() {
        let stock = side(
            "= 0\tA.f\n> 0\tA.f #0\n< 0\t(1 _)⟪not shown: a state; an object⟫\n> 1\tA.f #1\n< 1\t2\n\
             = 1\tA.g\n> 0\tA.g #0\n< 0\ta state⟪not shown: a state⟫\n\
             = 2\tA.h\n> 0\tA.h #0\n< 0\t\"⟪not shown: a text⟫\"\n",
        );
        let mut count = Count::default();
        count.add(&["A.f", "A.g", "A.h"].map(str::to_string), &stock);
        assert_eq!(count.answered, 4);
        assert_eq!(
            shown_in_part(&count.in_part),
            "shown in part: 2 functions\n      2  a state\n      1  an object"
        );
    }

    /// spec 040 FR105: a run says why functions were left out, the most frequent reason first, and how many
    /// definitions there are beside those it tried.
    #[test]
    fn the_reasons_for_leaving_functions_out_are_counted() {
        let left_out: BTreeMap<String, String> = [("a", "x"), ("b", "y"), ("c", "y")]
            .map(|(f, w)| (f.to_string(), w.to_string()))
            .into();
        let (names, others) = parse_names("A.f\nB.g\n# 7\tunsafe\n# 2\tx\n", "A");
        assert_eq!(names, ["A.f"]);
        assert_eq!(
            reasons(&left_out, &others),
            "left out:\n      7  unsafe\n      3  x\n      2  y"
        );
    }

    /// spec 040 FR105: more definitions left out than the list says, for one of its reasons or for a new
    /// one, fail a run; fewer don't.
    #[test]
    fn more_functions_left_out_than_listed_fail() {
        let left_out = |whys: &[&str]| -> BTreeMap<String, String> {
            let it = whys.iter().enumerate();
            it.map(|(i, w)| (format!("f{i}"), w.to_string())).collect()
        };
        let others = BTreeMap::from([("unsafe".to_string(), 5)]);
        let known = BTreeMap::from([("no value", 2), ("unsafe", 5), ("a proof", 9)]);
        let more = |whys: &[&str]| more_left_out(&known, &left_out(whys), &others);
        assert_eq!(more(&["no value: A", "no value: B"]), Vec::<String>::new());
        assert_eq!(more(&["no value: A"; 3]).len(), 1);
        let new = more(&["no instance: A"]);
        assert!(
            new[0].starts_with("1 definitions are not called: no instance"),
            "{new:?}"
        );
        assert_eq!(
            more_left_out(&known, &left_out(&[]), &[("unsafe".to_string(), 6)].into()).len(),
            1
        );
    }

    /// spec 040 FR105: what a function that's listed as different does to stock Lean's process counts for no other function.
    #[test]
    fn a_listed_function_has_a_process_of_its_own() {
        let names: Vec<String> = (0..25).map(|i| format!("f{i:02}")).collect();
        let list = parse_list("x", "= a fault\nf03\nf04\n~ at times\nf20\n").unwrap();
        let all = processes(&names, &list.differ);
        assert_eq!(all.concat(), names);
        let sizes: Vec<usize> = all.iter().map(|c| c.len()).collect();
        assert_eq!(sizes, [3, 1, 1, 10, 5, 1, 4]);
    }

    /// spec 040 FR105: the tracked list parses; a name needs a reason above it, and has one place.
    #[test]
    fn the_tracked_list_parses() {
        parse_list(LIST.file, LIST.text).unwrap();
        for wrong in ["A.f\n", "= \nA.f\n", "= a\nA.f\n~ b\nA.f\n"] {
            assert!(parse_list("x", wrong).is_err(), "{wrong:?}");
        }
        let text = "# about it\n! 7 no value\n= its text\nA.f\n#eval\n\n~ processors\nA.g\n";
        let list = parse_list("x", text).unwrap();
        assert_eq!(list.left_out, [("no value", 7)].into());
        assert!(parse_list("x", "! many no value\n").is_err());
        let of = |f: &str| (list.differ[f].text, list.differ[f].sometimes);
        assert_eq!(of("A.f"), ("its text", false));
        assert_eq!(of("#eval"), ("its text", false));
        assert_eq!(of("A.g"), ("processors", true));
    }

    /// spec 040 FR105: a run says how many functions differ for each reason of the list.
    #[test]
    fn the_listed_functions_that_differ_are_counted_by_reason() {
        let list = (parse_list("x", "= x\nA.f\nA.g\nA.h\n= y\nB.f\n").unwrap()).differ;
        let wrong = ["A.f", "A.h", "B.f", "C.f"].map(|f| (f.to_string(), Vec::new()));
        assert_eq!(
            listed_reasons(&list, &wrong.into()),
            "listed as different:\n      2  x\n      1  y"
        );
    }

    /// spec 040 FR105: a `lean` that is not slean's is refused in slean's place, before anything runs: stock
    /// Lean compared with itself finds no difference.
    #[test]
    fn stock_lean_in_sleans_place_is_refused() {
        let key = || KeyBuilder::new("test").finish();
        let slean = |traces| Slean {
            bin: PathBuf::from("/no/such/bin/lean"),
            id: key(),
            toolchain_id: key(),
            env: vec![],
            traces,
            sanitizer: false,
        };
        let reference = Reference {
            dir: PathBuf::from("/no/such"),
            version: String::new(),
            githash: String::new(),
        };
        let work = std::env::temp_dir().join(format!("slean-calls-itself-{}", std::process::id()));
        let opts = Options {
            modules: "Init".into(),
            filter: String::new(),
            types: vec!["Nat".into()],
            calls: 1,
            seed: 0,
            jobs: crate::room::AtOnce::Asked(1),
            rerun: false,
            whole: false,
            call: None,
        };
        let said = |traces| check(&reference, &slean(traces), &work, &opts).unwrap_err();
        assert!(said(false).contains("is not slean"), "{}", said(false));
        assert!(!work.exists());
        // (positive control: slean's own gets past it, to a program that is not there)
        assert!(!said(true).contains("is not slean"), "{}", said(true));
        let _ = std::fs::remove_dir_all(&work);
    }

    /// spec 040 FR105: the program starts again after a call that ends it, at the next one; a function
    /// whose calls end it [`ENDS`] times is left, and the calls to skip are given to it.
    #[test]
    #[cfg(unix)]
    fn a_process_that_ends_is_started_again_at_the_next_call() {
        let dir = std::env::temp_dir().join(format!("slean-calls-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        // A stand-in for the program: `f`'s calls 1 and 3 end it, `g`'s all do; it says what it was given.
        let sh = r#"first=$(printf '%s' "$CALLS" | cut -f6); from=$(printf '%s' "$CALLS" | cut -f7); skip=$(printf '%s' "$CALLS" | cut -f8); skip=$(tr '\n' ',' < "$skip")
if [ "$first" = 0 ]; then printf '= 0\tf\n'; for c in 0 1 2 3 4; do [ $c -lt $from ] && continue
  printf '> %s\tf %s %s\n' $c $c "$skip"; [ $c = 1 ] && exit 1; [ $c = 3 ] && exit 1; printf '< %s\t%s\n' $c $c; done; from=0; fi
if [ "$first" -le 1 ]; then printf '= 1\tg\n'; printf '> %s\tg\n' $from; exit 1; fi
printf '= 2\th\n> 0\th\n< 0\tok\n.\n'"#;
        let lean = Spec::new("/bin/sh", &dir).args(["-c", sh, "sh"]);
        let asked = Asked {
            how: "run",
            ty: "Nat",
            calls: 5,
            seed: 0,
        };
        let names: Vec<String> = ["f", "g", "h"].map(str::to_string).to_vec();
        let skip = BTreeSet::from([(0, 7), (2, 1)]);
        let (ran, cuts) =
            call(&lean, &dir, "t", asked, &names, Calls::But(&skip), PATIENCE).unwrap();
        let s = ran.side;
        let _ = std::fs::remove_dir_all(&dir);
        let at: Vec<(usize, Option<usize>)> = cuts.iter().map(|(i, c, _)| (*i, *c)).collect();
        assert_eq!(
            at,
            [
                (0, Some(1)),
                (0, Some(3)),
                (1, Some(0)),
                (1, Some(1)),
                (1, Some(2))
            ]
        );
        let of = |f: &str| -> Vec<(usize, Said)> {
            let it = s.calls.iter().filter(|((g, _), _)| g == f);
            it.map(|((_, c), (_, said))| (*c, said.clone())).collect()
        };
        let answer = |t: &str| Said::Answer(t.to_string());
        assert_eq!(
            of("f"),
            [
                (0, answer("0")),
                (1, Said::Ended),
                (2, answer("2")),
                (3, Said::Ended),
                (4, answer("4"))
            ]
        );
        assert_eq!(
            of("g"),
            [(0, Said::Ended), (1, Said::Ended), (2, Said::Ended)]
        );
        assert_eq!(of("h"), [(0, answer("ok"))]);
        assert_eq!(s.left_out.keys().collect::<Vec<_>>(), ["g"]);
        assert!(s.left_out["g"].starts_with("given up after 3 calls"));
        assert_eq!(s.calls[&("f".to_string(), 0)].0, "f 0 0 7,2 1,");
    }
}
