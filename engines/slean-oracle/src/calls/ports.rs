//! `cargo xtask oracle ports` (spec 040 FR126): each function that slean has in Rust, beside the code that Lean
//! compiled its definition to.
//!
//! A Rust function that answers otherwise than the definition gives one term two values: `rfl` sees the one and
//! `native_decide` the other, and that proves `False`. The library's modules hold the code that Lean made of each
//! definition, and slean's interpreter can run it. So one process asks both: `data/ports.lean` gives that code
//! another name, with the helpers that Lean made for it, and makes each call twice. Whatever else the code calls
//! stays as it is, so a difference is in that one function. An instance is asked as the object that it is, which
//! compiled code never does where it knows the instance: it puts the definition in its place.
//!
//! No stock Lean is needed, and so little time that every landing can wait for it. What it can't see is what
//! slean's interpreter has wrong as well, and a function whose arguments slean keeps in a form of its own, which
//! Lean's code can't read: those are listed as not compared, and `oracle calls` asks stock Lean.

use super::*;

/// Compiled to machine code, since most of the time goes to making arguments and showing answers. What it can't do in Lean is
/// in the other file: show any object as it lies in memory, and make many programs out of one.
const PROGRAM: Program<'_> = Program {
    files: &[
        ("Calls.lean", include_str!("../../data/ports.lean")),
        (
            "ports-helpers.c",
            include_str!("../../data/ports-helpers.c"),
        ),
    ],
    steps: &[
        &["lean", "Calls.lean", "-o", "Calls.olean", "-c", "Calls.c"],
        &[
            "leanc",
            "Calls.c",
            "ports-helpers.c",
            "-shared",
            "-fPIC",
            "-O1",
            "-DLEAN_EXPORTING",
            "-o",
            LIBRARY,
        ],
    ],
};
const LIBRARY: &str = "calls.so";

/// The functions that differ, and those that aren't compared, by reason.
const PORTS_LIST: Tracked = Tracked {
    file: "data/ports-differences.txt",
    text: include_str!("../../data/ports-differences.txt"),
};

/// What the program has wrong on purpose: in a number, in an instance's method, in the steps of a monad, in the order of equal elements; in what an action
/// leaves behind (a metavariable's value, a new one's type, a note in the environment, the goals, the options, where an error or a
/// message stands), in a panic, in an environment that's given back, in a term that's printed as another one, by an end of the process behind calls that never come back, by one that comes the first time alone and by one behind a
/// right answer; and far inside of an answer. A run that doesn't find each of them has compared nothing.
const PLANTED: [&str; 40] = [
    "Calls.Planted.number",
    "Calls.Planted.inst",
    "Calls.Planted.steps",
    "Calls.Planted.ties",
    "Calls.Planted.once",
    "Calls.Planted.behind",
    "Calls.Planted.deep",
    "Calls.Planted.far",
    "Calls.Planted.inside",
    "Calls.Planted.text",
    "Calls.Planted.arrow",
    "Calls.Planted.note",
    "Calls.Planted.assigns",
    "Calls.Planted.notes",
    "Calls.Planted.closes",
    "Calls.Planted.sets",
    "Calls.Planted.writes",
    "Calls.Planted.opens",
    "Calls.Planted.informs",
    "Calls.Planted.says",
    "Calls.Planted.declares",
    "Calls.Planted.names",
    "Calls.Planted.ticks",
    "Calls.Planted.reports",
    "Calls.Planted.splits",
    "Calls.Planted.solves",
    "Calls.Planted.breaks",
    "Calls.Planted.asks",
    "Calls.Planted.errs",
    "Calls.Planted.points",
    "Calls.Planted.tags",
    "Calls.Planted.traces",
    "Calls.Planted.expects",
    "Calls.Planted.fails",
    "Calls.Planted.throws",
    "Calls.Planted.counts",
    "Calls.Planted.syncs",
    "Calls.Planted.shows",
    "Calls.Planted.exports",
    "Calls.Planted.lost",
];

/// The least number of answers that a whole run compares.
const LEAST: usize = 2_000_000;

/// What a call may take: Lean's code is interpreted, so it's late more often than the function itself.
const LIMITS: Limits = Limits {
    time: Duration::from_secs(4),
    memory_kb: 2560 * 1024,
};

/// After how many calls that end the program, or never come back, a function's other calls are not made.
const GIVEN_UP: usize = 6;

/// A function that was to get more calls and has fewer answers than this is named.
const FEW: usize = 10;

/// How many functions a run may give up that the list doesn't name: a slow machine is no fault of theirs.
const SLOW: usize = 40;

/// Whether another machine, or a quieter one, may compare a function that wasn't compared for the reason `why`.
fn by_the_machine(why: &str) -> bool {
    why.starts_with("given up after ") || why == NO_ANSWER
}

const NO_ANSWER: &str = "Lean's code answers none of its calls";

/// Asks each of the library's functions that `ports` names, and Lean's code of it: a summary, or the differences.
pub fn check_ports(
    slean: &Slean,
    work: &Path,
    ports: &BTreeSet<String>,
    opts: &Options,
) -> Result<String, String> {
    let started = Instant::now();
    if !slean.traces {
        return Err(format!(
            "{} is not slean (it does not know --slean-version): nothing was compared",
            slean.bin.display()
        ));
    }
    let known = parse_list(PORTS_LIST.file, PORTS_LIST.text)?;
    let dir = work.join("ports");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let id = slean.id.hex();
    let ours = |tool: &str| sleans(slean, tool, &dir);
    let program = compiled(&PROGRAM, &ours, &dir, &id, &opts.modules)?;
    let load = format!("--load-dynlib={}", program.cwd.join(LIBRARY).display());
    let program = program.arg(load);
    let mut key = KeyBuilder::new("ports-list");
    PROGRAM.key(&mut key);
    key.str(&id).str(&opts.modules);
    let list = dir.join(format!("names-{}.txt", &key.finish().hex()[..24]));
    let all = listed(&program, &list, opts)?;
    let (mut names, _) = parse_names(&all, &opts.filter);
    names.retain(|n| ports.contains(n));
    let elsewhere = not_called(&all, ports, names.len(), &opts.filter);
    let found = names.len();
    names.splice(0..0, PLANTED.map(String::from));
    // (what elaborates comes last in the library and takes longest: begun first, it holds nobody up at the end)
    names.reverse();

    let mut sum = Sum::default();
    for ty in &opts.types {
        sum.add(&names, ty, both(&program, &dir, &names, (ty, opts))?);
        eprintln!("  ports: {ty}: {} s", started.elapsed().as_secs());
    }
    let missed: Vec<&str> = (PLANTED.into_iter())
        .filter(|f| sum.wrong.remove(*f).is_none())
        .collect();
    if !missed.is_empty() {
        return Err(format!(
            "ports: {} wrong on purpose (data/ports.lean) and not found: nothing was compared",
            missed.join(", ")
        ));
    }
    let Sum {
        mut called,
        left_out,
        answered,
        unanswered,
        varies,
        in_part,
        mut wrong,
        late,
        planned,
        answers,
    } = sum;
    called.retain(|f| !PLANTED.contains(&f.as_str()));
    // (a line on standard error, a panic's most of all, is seen, and no answer: said, and no fault)
    let prints = take_prints(&mut wrong);
    let compared = format!(
        "ports: {} of the library's {found} functions with a Rust function of their own that can be called, \
         beside Lean's code of them: {answered} answers compared, {unanswered} calls that this code does not \
         answer; {} functions differ, {} of them listed; {} not compared; {} s",
        called.len(),
        wrong.len(),
        (wrong.keys())
            .filter(|f| known.differ.contains_key(f.as_str()))
            .count(),
        left_out.len(),
        started.elapsed().as_secs(),
    );
    let (mut text, slow) = not_listed(&known, &wrong, &left_out);
    if slow.len() > SLOW {
        text.extend(
            slow.iter()
                .map(|f| format!("{f}: not compared: {}", left_out[f])),
        );
    }
    if opts.whole {
        let vain = listed_in_vain(&known, &wrong, &called);
        if !vain.is_empty() {
            let to = work.join("ports-differences.shorter");
            let shorter = without(PORTS_LIST.text, slean_base::lean_release::ANSWERS_AS, &vain);
            std::fs::write(&to, shorter).map_err(|e| format!("{}: {e}", to.display()))?;
            let (file, to) = (PORTS_LIST.file, to.display());
            text.push(format!("{file} without what it names for nothing: {to}"));
        }
        text.extend(vain.into_values());
        if answered < LEAST {
            return Err(format!("{compared}: too few"));
        }
    }
    // (all of them, for whoever looks into it)
    let all: String = (wrong.iter())
        .map(|(f, texts)| format!("{f}: {} calls\n  {}\n", texts.len(), texts.join("\n  ")))
        .chain((left_out.iter()).map(|(f, why)| format!("{f}: not compared: {why}\n")))
        .collect();
    let report = work.join("ports-differences.txt");
    std::fs::write(&report, all).map_err(|e| format!("{}: {e}", report.display()))?;
    let why = format!(
        "{elsewhere}\n{}\n{}\nthe same answers, and something else on standard error (a panic that one of the two reports): {}\nfewer than {FEW} answers, though more were asked for: {}\nnot compared this time: {}\ncalls that Lean's code answers and the function itself doesn't in {} s, so that nobody knows: {}\nby an address or the time, Lean's code itself says something else the second time: {}\n{}",
        listed_reasons(&known.differ, &wrong),
        not_compared(&known, &left_out),
        (prints.iter().map(|(f, n)| format!("{f} ({n})")))
            .collect::<Vec<_>>()
            .join(", "),
        few(&planned, &answers).join(", "),
        slow.join(", "),
        5 * LIMITS.time.as_secs(),
        (late.iter().filter(|(f, _)| !PLANTED.contains(&f.as_str())))
            .map(|(f, n)| format!("{f} ({n})"))
            .collect::<Vec<_>>()
            .join(", "),
        Vec::from_iter(varies).join(", "),
        shown_in_part(&in_part)
    );
    if text.is_empty() {
        return Ok(format!("{compared}\n{why}"));
    }
    let more = text.len().saturating_sub(SHOWN);
    text.truncate(SHOWN);
    if more > 0 {
        text.push(format!("… and {more} more"));
    }
    Err(format!(
        "{compared}\nNot as Lean's code (all in {}):\n{}\n{why}",
        report.display(),
        text.join("\n")
    ))
}

/// What the runs for each type say together.
#[derive(Default)]
struct Sum {
    called: BTreeSet<String>,
    /// Why the others aren't.
    left_out: BTreeMap<String, String>,
    answered: usize,
    /// How many calls Lean's code doesn't answer.
    unanswered: usize,
    /// The functions that go by an address, or by the time: Lean's code itself says something else the second time.
    varies: BTreeSet<String>,
    /// What isn't shown of an answer, each with the functions that give such an answer.
    in_part: BTreeMap<String, BTreeSet<String>>,
    /// The calls that differ, by function.
    wrong: BTreeMap<String, Vec<String>>,
    /// How many calls of a function Lean's code answers and the function itself doesn't in 20 s.
    late: BTreeMap<String, usize>,
    /// How many calls each function with parameters was to get, and how many answers of each were compared.
    planned: BTreeMap<String, usize>,
    answers: BTreeMap<String, usize>,
}

/// What stands before what a call prints, behind its answer.
const PRINTS: &str = "; it prints: ";

/// Whether the two answers in the text of a difference are the same but for what the call prints.
fn prints_alone(text: &str) -> bool {
    let answer = |of: &str| {
        let l = text.lines().find_map(|l| l.trim_start().strip_prefix(of))?;
        // (what isn't shown of the answer stands behind it)
        let (said, printed) = l.split_once(PRINTS).unwrap_or((l, ""));
        let hidden = printed.rfind("⟪not shown: ").map_or("", |i| &printed[i..]);
        Some(format!("{said}{hidden}"))
    };
    answer("Lean's code: ")
        .is_some_and(|a| answer("the Rust: ").is_some_and(|b| a.trim() == b.trim()))
}

/// Takes the functions out of `wrong` whose calls all differ in what they print alone, each with how many of them do.
fn take_prints(wrong: &mut BTreeMap<String, Vec<String>>) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    wrong.retain(|f, texts| {
        let alone = texts.iter().all(|t| prints_alone(t));
        if alone {
            out.insert(f.clone(), texts.len());
        }
        !alone
    });
    out
}

/// The functions that were asked for more, and compared by fewer than [`FEW`] answers, each with how many.
fn few(planned: &BTreeMap<String, usize>, answers: &BTreeMap<String, usize>) -> Vec<String> {
    let of = |f: &String| answers.get(f).copied().unwrap_or(0);
    (planned.iter())
        .filter(|(f, n)| **n >= FEW && (1..FEW).contains(&of(f)) && !PLANTED.contains(&f.as_str()))
        .map(|(f, _)| format!("{f} ({})", of(f)))
        .collect()
}

/// What of `ports`, the names that have a Rust function, isn't asked at all, by why (`all`: the program's list).
fn not_called(all: &str, ports: &BTreeSet<String>, asked: usize, filter: &str) -> String {
    let mut n: BTreeMap<&str, usize> = BTreeMap::new();
    let of = |l: &'_ str| l.contains(filter);
    for (name, why) in all
        .lines()
        .filter_map(|l| l.strip_prefix("- ")?.split_once('\t'))
    {
        if of(name) && ports.contains(name) {
            *n.entry(why).or_default() += 1;
        }
    }
    let named = ports.iter().filter(|p| of(p)).count();
    let rest = named - asked - n.values().sum::<usize>();
    let mut n: Vec<(&str, usize)> = n.into_iter().collect();
    n.sort_by_key(|(why, n)| (std::cmp::Reverse(*n), *why));
    let lines = n.iter().map(|(why, n)| format!("\n  {n:>5}  {why}"));
    format!(
        "of {named} names that have a Rust function {asked} are asked; the others:{}\n  {rest:>5}  not a definition of these modules",
        lines.collect::<String>()
    )
}

impl Sum {
    fn add(&mut self, names: &[String], ty: &str, said: Ran) {
        let Ran {
            ran,
            unanswered,
            late,
        } = said;
        self.unanswered += unanswered;
        for (f, _) in late {
            *self.late.entry(f).or_default() += 1;
        }
        for f in names {
            let of = ran.code.calls.range((f.clone(), 0)..);
            let of = of.take_while(|(k, _)| k.0 == *f);
            if of.clone().any(|(_, (_, s))| *s == Said::Varies) {
                self.varies.insert(f.clone());
            }
            let other = of.filter(|(_, (_, s))| matches!(s, Said::Answer(_) | Said::Varies));
            let n = ran.same.get(f).copied().unwrap_or(0) + other.count();
            if n > 0 {
                self.answered += n;
                *self.answers.entry(f.clone()).or_default() += n;
                self.called.insert(f.clone());
                continue;
            }
            let why = ran.code.left_out.get(f).map(String::as_str);
            let why = why.unwrap_or(NO_ANSWER);
            self.left_out.insert(f.clone(), why.to_string());
        }
        self.left_out.retain(|f, _| !self.called.contains(f));
        for (what, of) in ran.in_part {
            self.in_part.entry(what).or_default().extend(of);
        }
        for (f, n) in ran.planned {
            *self.planned.entry(f).or_default() += n;
        }
        for (f, texts) in differences(&ran.code, &ran.side) {
            let texts = texts.into_iter().map(|t| {
                let t = t.replacen("\n    stock: ", "\n    Lean's code: ", 1);
                let t = t.replacen("\n    slean: ", "\n    the Rust:    ", 1);
                format!("[{ty}] {t}")
            });
            self.wrong.entry(f).or_default().extend(texts);
        }
    }
}

/// A run: of the calls whose two answers differ all is said, of the others how many there are.
struct Ran {
    ran: Reader,
    /// How many calls Lean's code doesn't answer.
    unanswered: usize,
    /// The calls that Lean's code answers and the function itself never did ([`never_answered`]).
    late: Vec<(String, usize)>,
}

/// Asks each of `names` and Lean's code of it, and once more, with more time and memory, those that differ or whose process ended or was late in
/// a call of their own. The ends in Lean's code are asked once more with that code in the function's place, too ([`not_leans_own`]).
fn both(
    program: &Spec,
    dir: &Path,
    names: &[String],
    (ty, opts): (&str, &Options),
) -> Result<Ran, String> {
    let first = ask(program, dir, names, (ty, opts), ("code", LIMITS))?;
    let (mut ran, ends) = first;
    let of_code = |e: &&End| e.who == "code" && !e.given_up();
    let unanswered = ends.iter().filter(of_code).count();
    let (time, memory_kb) = (5 * LIMITS.time, 2 * LIMITS.memory_kb);
    let limits = Limits { time, memory_kb };
    let mut again: BTreeSet<String> = differences(&ran.code, &ran.side).into_keys().collect();
    again.extend(
        ends.iter()
            .filter(|e| e.who == "itself")
            .map(|e| e.function.clone()),
    );
    let mut late = Vec::new();
    if !again.is_empty() {
        let again: Vec<String> = again.into_iter().collect();
        let (second, _) = ask(program, dir, &again, (ty, opts), ("whole", limits))?;
        varying(&mut ran.code, &second.code);
        for (call, said) in &mut ran.code.calls {
            if second
                .code
                .calls
                .get(call)
                .is_some_and(|s| s.1 == Said::Varies)
            {
                said.1 = Said::Varies;
            }
        }
        late = never_answered(&ends, &second);
        for (call, said) in second.code.calls {
            let port = second.side.calls.get(&call);
            if matches!(said.1, Said::Answer(_))
                && port != Some(&said)
                && !ran.code.calls.contains_key(&call)
            {
                ran.side
                    .calls
                    .extend(port.map(|p| (call.clone(), p.clone())));
                ran.code.calls.insert(call, said);
            }
        }
        own_ends(&ends, &mut ran);
    }
    let in_code: BTreeSet<String> = ends
        .iter()
        .filter(|e| e.how == "ended" && e.who != "itself")
        .map(|e| e.function.clone())
        .collect();
    if !in_code.is_empty() {
        let in_code: Vec<String> = in_code.into_iter().collect();
        let (alone, _) = ask(program, dir, &in_code, (ty, opts), ("alone", limits))?;
        not_leans_own(&ends, &alone.code, &mut ran);
    }
    Ok(Ran {
        ran,
        unanswered,
        late,
    })
}

/// A difference in the call `c` of `f` that no answer shows: the process ended there, `why`.
fn end_counts(ran: &mut Reader, f: &str, c: usize, place: Option<&String>, why: &str) {
    let call = (f.to_string(), c);
    let args = format!("{f} #{c} ({why})");
    let how = place.map_or(Said::Ended, |at| Said::EndedAt(at.clone()));
    ran.side.calls.insert(call.clone(), (args.clone(), how));
    let answer = Said::Answer("an answer".into());
    ran.code.calls.insert(call, (args, answer));
}

/// Each end of the process in a call of the function itself is a difference, whatever the function said when it was asked again: a function
/// that writes where it shouldn't ends the process or doesn't, as it comes. (Lean's code had answered that call.)
fn own_ends(ends: &[End], ran: &mut Reader) {
    let own = |e: &&End| e.who == "itself" && e.how == "ended";
    for e in ends.iter().filter(own) {
        let Some(c) = e.call else { continue };
        if ran.side.calls.get(&(e.function.clone(), c)).is_none() {
            end_counts(
                ran,
                &e.function,
                c,
                e.place.as_ref(),
                "the second time it doesn't end there, or isn't asked",
            );
        }
    }
}

/// The calls of the functions themselves that were late, or took too much memory, and that the second run, with five times the time, answers
/// neither: it had given the function up, or gave it up there.
fn never_answered(ends: &[End], second: &Reader) -> Vec<(String, usize)> {
    let own = |e: &&End| e.who == "itself" && matches!(&e.how[..], "late" | "memory");
    let call = |e: &End| Some((e.function.clone(), e.call?));
    let calls = ends.iter().filter(own).filter_map(call);
    let answered = |s: &Side, call: &(String, usize)| {
        matches!(s.calls.get(call), Some((_, Said::Answer(_) | Said::Varies)))
    };
    calls
        .filter(|c| !answered(&second.code, c) || !answered(&second.side, c))
        .collect()
}

/// The ends of the process in Lean's code, `ends`, in calls that `alone` (the same ones, each asked of Lean's code twice, with more time and
/// memory) answers are of the function that had been asked before: it had broken something, and its own answer was written by then. Where that
/// code gives no answer by itself either, nobody knows.
fn not_leans_own(ends: &[End], alone: &Side, ran: &mut Reader) {
    let in_code = |e: &&End| e.how == "ended" && e.who != "itself";
    let answers = |f: &str, c| {
        let said = alone.calls.get(&(f.to_string(), c));
        matches!(said, Some((_, Said::Answer(_) | Said::Varies)))
    };
    for e in ends.iter().filter(in_code) {
        // (a program that ended between two calls had done the first one, or more)
        let c = e.call.unwrap_or(0);
        if answers(&e.function, c) {
            end_counts(
                ran,
                &e.function,
                c,
                e.place.as_ref(),
                "Lean's code by itself answers that one: the function broke something before",
            );
        }
    }
}

/// A program that ended, was late with a call or took too much memory; `who` was asked then: Lean's `code`, or the
/// function `itself`.
#[derive(Debug)]
struct End {
    function: String,
    /// None: between two calls.
    call: Option<usize>,
    who: String,
    how: String,
    /// Where in slean's sources, if its report says so.
    place: Option<String>,
}

impl End {
    /// The function's other calls aren't made.
    fn given_up(&self) -> bool {
        self.how == "given up"
    }
}

/// The lines `<name> <call> <who> <how>[ <place>]` of the file `ended` (`data/ports-helpers.c`).
fn parse_ends(text: &str, names: &[String]) -> Vec<End> {
    let one = |l: &str| {
        let mut parts = l.splitn(4, ' ');
        let function = names.get(parts.next()?.parse::<usize>().ok()?)?.clone();
        let call = parts.next()?.parse().ok();
        let (who, how) = (parts.next()?.to_string(), parts.next()?);
        let (how, place) = match how.split_once(' ') {
            Some(("ended", place)) => ("ended", Some(place.trim_end_matches(':').to_string())),
            _ => (how, None),
        };
        Some(End {
            function,
            call,
            who,
            how: how.to_string(),
            place,
        })
    };
    text.lines().filter_map(one).collect()
}

/// Takes into `ran` what is known of the programs that ended.
fn take_ends(ran: &mut Reader, ends: &[End]) {
    for e in ends {
        let f = &e.function;
        match (e.call, &e.how[..]) {
            (Some(_), "given up") => {
                let why = format!(
                    "given up after {GIVEN_UP} calls that ended the process or gave no answer"
                );
                ran.leave_out(f, &why);
            }
            // (the limits are ours: no end of the function's own)
            (Some(c), "late" | "memory") => ran.ended(f, c, &Said::Silent),
            (Some(c), _) => {
                if let Some(at) = &e.place {
                    ran.ended(f, c, &Said::EndedAt(at.clone()));
                }
            }
            // Between two calls: the arguments of the next, or the function itself, ended it.
            (None, _) => {
                let why = "making the function or its arguments ended the process";
                ran.leave_out(f, why);
            }
        }
    }
}

/// One run over `names`: many programs that the first one makes of itself (`data/ports.lean`, `crowd`), which share
/// what it has set up. `how`: `code` or `whole`, and what a call may take.
fn ask(
    program: &Spec,
    dir: &Path,
    names: &[String],
    (ty, opts): (&str, &Options),
    (how, limits): (&str, Limits),
) -> Result<(Reader, Vec<End>), String> {
    // (its own directory: another run may be at the same)
    let dir = dir.join(format!(
        "{}-{how}-{}",
        std::process::id(),
        ty.replace(' ', "-")
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let write = |name: &str, text: String| -> Result<String, String> {
        let p = dir.join(name);
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))?;
        Ok(p.display().to_string())
    };
    let list = write("names", names.join("\n") + "\n")?;
    let skip = write("skip", String::new())?;
    let room = opts.jobs.now(names.len());
    let (jobs, calls, seed) = (room.at_once, opts.calls, opts.seed);
    let (seconds, megabytes) = (limits.time.as_secs(), limits.memory_kb / 1024);
    let crowd = format!(
        "crowd\t{jobs}\t{seconds}\t{megabytes}\t{GIVEN_UP}\t{}",
        dir.display()
    );
    let what = format!("{crowd}\t{how}\t{list}\t{ty}\t{calls}\t{seed}\t0\t0\t{skip}");
    // (one thread: a forked program has no others)
    let spec = program
        .clone()
        .env("CALLS", what)
        .env("LEAN_NUM_THREADS", "1");
    let log = dir.join("log");
    let o = process::run_split(&spec, &log, &log)?;
    if o.exit.code() != Some(0) {
        let last = process::tail(&log, 20);
        return Err(format!("{} (`{how}`): {}: {last}", spec.display(), o.exit));
    }
    let mut ran = Reader::default();
    for k in 0..jobs {
        let p = dir.join(format!("out.{k}"));
        // (what a function prints itself need not be text)
        let text = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        for l in String::from_utf8_lossy(&text).lines() {
            ran.line(l);
        }
        ran.at = None;
    }
    let ended = dir.join("ended");
    let ended = std::fs::read_to_string(&ended).map_err(|e| format!("{}: {e}", ended.display()))?;
    let ends = parse_ends(&ended, names);
    take_ends(&mut ran, &ends);
    let _ = std::fs::remove_dir_all(&dir);
    Ok((ran, ends))
}

/// What a run found that the list doesn't name: a function that differs, and one that isn't compared; beside them the
/// functions that this machine had no time for.
fn not_listed(
    known: &List<'_>,
    wrong: &BTreeMap<String, Vec<String>>,
    left_out: &BTreeMap<String, String>,
) -> (Vec<String>, Vec<String>) {
    let (mut out, mut slow) = (Vec::new(), Vec::new());
    for (f, texts) in wrong {
        if !known.differ.contains_key(f.as_str()) {
            let n = texts.len();
            out.push(format!("{f}: {n} calls differ, the first:\n  {}", texts[0]));
        }
    }
    for (f, why) in left_out {
        let sometimes = known.differ.get(f.as_str()).is_some_and(|r| r.sometimes);
        if sometimes || known.unseen.contains_key(f.as_str()) {
            continue;
        }
        match by_the_machine(why) {
            true => slow.push(f.clone()),
            false => out.push(format!("{f}: not compared: {why}")),
        }
    }
    (out, slow)
}

/// What the list names for nothing, by the function: one that no longer differs, and one that is compared by now.
fn listed_in_vain(
    known: &List<'_>,
    wrong: &BTreeMap<String, Vec<String>>,
    called: &BTreeSet<String>,
) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let file = PORTS_LIST.file;
    for (f, reason) in &known.differ {
        if !reason.sometimes && called.contains(*f) && !wrong.contains_key(*f) {
            let why = format!("{f}: listed in {file}, but it does not differ");
            out.insert(f.to_string(), why);
        }
    }
    for (f, reason) in &known.unseen {
        if called.contains(*f) && !by_the_machine(reason.text) {
            let why = format!("{f}: listed in {file} as not compared, but it is");
            out.insert(f.to_string(), why);
        }
    }
    out
}

/// The list `text` without the names of `vain`, which it names for nothing on Lean `version`: one that it names for some
/// versions is left for the others. A reason that no name is left for goes, too.
fn without(text: &str, version: &str, vain: &BTreeMap<String, String>) -> String {
    let mut out: Vec<String> = Vec::new();
    let reason = |l: &str| ["= ", "~ ", "? "].iter().any(|m| l.starts_with(m));
    let empty = |out: &mut Vec<String>| {
        if out.last().is_some_and(|l| reason(l)) {
            out.pop();
        }
    };
    for l in text.lines() {
        let (name, of) = l.split_once(" @ ").unwrap_or((l, version));
        if vain.contains_key(name) && of.split(' ').any(|v| v == version) {
            let left: Vec<&str> = of.split(' ').filter(|v| *v != version).collect();
            if !left.is_empty() {
                out.push(format!("{name} @ {}", left.join(" ")));
            }
            continue;
        }
        if l.is_empty() || reason(l) {
            empty(&mut out);
        }
        if !(l.is_empty() && out.last().is_some_and(String::is_empty)) {
            out.push(l.to_string());
        }
    }
    empty(&mut out);
    out.join("\n").trim_end().to_string() + "\n"
}

/// The functions that aren't compared, by the list's reason: a run's yes says nothing of them.
fn not_compared(known: &List<'_>, left_out: &BTreeMap<String, String>) -> String {
    let mut by: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for f in left_out.keys() {
        if let Some(reason) = known.unseen.get(f.as_str()) {
            by.entry(reason.text).or_default().push(f);
        }
    }
    let lines = by.iter().map(|(why, of)| {
        let (n, of) = (of.len(), of.join(", "));
        format!("\n  {n:>5}  {why}: {of}")
    });
    format!("not compared:{}", lines.collect::<String>())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR126: a function that differs in what it prints alone is said, and no fault.
    #[test]
    fn what_a_call_prints_is_no_answer() {
        let of =
            |a: &str, b: &str| format!("A.f #1 (2)\n    Lean's code: {a}\n    the Rust:    {b}");
        assert!(prints_alone(&of("3", "3; it prints: PANIC at A.g")));
        assert!(prints_alone(&of(
            "3; it prints: PANIC at A.h⟪not shown: a state⟫",
            "3⟪not shown: a state⟫"
        )));
        assert!(!prints_alone(&of(
            "3; it prints: PANIC at A.g",
            "4; it prints: PANIC at A.g"
        )));
        assert!(!prints_alone(
            "A.f #1 (2)\n    Lean's code: 3\n    slean: the process ended"
        ));
        let mut wrong = BTreeMap::from([
            (
                "A.f".to_string(),
                vec![of("3", "3; it prints: x"), of("4", "4; it prints: x")],
            ),
            (
                "A.g".to_string(),
                vec![of("3", "3; it prints: x"), of("4", "5")],
            ),
        ]);
        let prints = take_prints(&mut wrong);
        assert_eq!(prints, BTreeMap::from([("A.f".to_string(), 2)]));
        assert_eq!(Vec::from_iter(wrong.keys()), ["A.g"]);
    }

    /// spec 040 FR126: the tracked list parses, and names no function twice.
    #[test]
    fn the_ports_list_parses() {
        let known = parse_list(PORTS_LIST.file, PORTS_LIST.text).unwrap();
        assert!(!known.unseen.is_empty());
        for f in PLANTED {
            assert!(!known.differ.contains_key(f) && !known.unseen.contains_key(f));
        }
        assert!(parse_list("x", "? a\nA.f\n= b\nA.f\n").is_err());
        assert!(parse_list("x", "= a\nA.f\n? b\nA.f\n").is_err());
        // (one list for every version of Lean)
        let both = "= a\nA.f @ 4.33.1 4.34.1\nA.g\n? b\nA.f @ 4.37.0\n";
        let of = |v| parse_list_of("x", both, v).unwrap();
        assert!(of("4.34.1").differ.contains_key("A.f") && of("4.34.1").unseen.is_empty());
        assert!(of("4.37.0").unseen.contains_key("A.f") && of("4.36.0").differ.len() == 1);
    }

    fn read(text: &str) -> Reader {
        let mut r = Reader::default();
        for l in text.lines() {
            assert!(!r.line(l));
        }
        r
    }

    /// spec 040 FR126 (positive controls): of one stream of lines both sides are read; a program that ends in a
    /// function's own answer counts against the function, and one that ends in Lean's code against nobody.
    #[test]
    fn both_sides_are_read_from_one_run() {
        let text = "= 0\tA.f\n> 0\tA.f #0 (1)\n: 0\t2\n< 0\t2\n> 1\tA.f #1 (2)\n: 1\t3\n< 1\t4\n\
                    > 2\tA.f #2 (3)\n: 2\t5\n> 3\tA.f #3 (4)\n";
        let mut r = read(text);
        r.ended("A.f", 3, &Said::Silent);
        let d = differences(&r.code, &r.side);
        let texts = &d["A.f"];
        assert_eq!(texts.len(), 2, "{texts:?}");
        assert!(texts[0].contains("stock: 3") && texts[0].contains("slean: 4"));
        assert!(texts[1].contains("stock: 5") && texts[1].contains("the process ended"));
        assert_eq!(r.code.calls[&("A.f".to_string(), 3)].1, Said::Silent);
        assert_eq!(r.side.calls[&("A.f".to_string(), 2)].1, Said::Ended);
    }

    /// spec 040 FR126: how the programs ended is read by the function's place in the list: a late call, a function
    /// given up, one whose arguments can't be made.
    #[test]
    fn the_ends_of_the_programs_are_read() {
        let names = ["A.f", "A.g", "A.h"].map(String::from);
        let mut r = read(
            "= 0\tA.f\n> 7\tA.f #7 (1)\n> 8\tA.f #8 (1)\n: 8\t2\n= 1\tA.g\n> 0\tA.g #0 (1)\n: 0\t2\n",
        );
        let ended = "0 7 code late\n1 0 itself ended a/b.rs:7:1:\n1 0 itself given up\n2 - - ended\n9 1 code late\n0 8 itself memory\n";
        let ends = parse_ends(ended, &names);
        assert_eq!(ends.len(), 5);
        assert_eq!((&ends[1].who[..], ends[1].given_up()), ("itself", false));
        take_ends(&mut r, &ends);
        assert_eq!(r.code.calls[&("A.f".to_string(), 7)].1, Said::Silent);
        assert_eq!(r.side.calls[&("A.f".to_string(), 8)].1, Said::Silent);
        assert_eq!(
            r.side.calls[&("A.g".to_string(), 0)].1,
            Said::EndedAt("a/b.rs:7:1".into())
        );
        assert!(r.code.left_out["A.g"].starts_with("given up after 6"));
        assert!(r.code.left_out["A.h"].starts_with("making the function"));
        assert!(!r.code.left_out.contains_key("A.f"));
        assert_eq!(r.side.left_out.len(), 2);
    }

    /// spec 040 FR126: an end of the process in the function's own call is a difference, also where the second run answers that call or
    /// doesn't come to it; a late one is told apart, unless the second run has both answers.
    #[test]
    fn an_end_of_its_own_counts_whatever_the_second_run_says() {
        let names = ["A.f", "A.g"].map(String::from);
        let ended = "0 3 code late\n0 4 itself ended a/b.rs:7:1:\n0 5 itself late\n1 2 itself ended\n1 3 itself late\n";
        let ends = parse_ends(ended, &names);
        let mut ran = read("= 0\tA.f\n+ 0\t\n= 1\tA.g\n+ 0\t\n");
        let second =
            read("= 1\tA.g\n> 2\tA.g #2 (1)\n: 2\t7\n< 2\t7\n> 3\tA.g #3 (1)\n: 3\t7\n< 3\t7\n");
        own_ends(&ends, &mut ran);
        let d = differences(&ran.code, &ran.side);
        assert_eq!(d.keys().collect::<Vec<_>>(), ["A.f", "A.g"]);
        assert_eq!(d["A.f"].len(), 1, "{d:?}");
        assert!(d["A.f"][0].contains("#4 (") && d["A.f"][0].contains("a/b.rs:7:1"));
        assert!(d["A.g"][0].contains("#2 ("));
        assert_eq!(never_answered(&ends, &second), [("A.f".to_string(), 5)]);
    }

    /// spec 040 FR126: an end of the process in Lean's code is the function's own doing where that code by itself answers the call; where it
    /// doesn't, nobody knows.
    #[test]
    fn an_end_behind_a_right_answer_is_the_functions_own() {
        let names = ["A.f", "A.g", "A.h"].map(String::from);
        let ends = parse_ends(
            "0 3 code ended\n0 5 code ended c.rs:1:1:\n1 2 code ended\n1 9 code late\n2 - - ended\n",
            &names,
        );
        let alone = read(
            "= 0\tA.f\n> 5\tA.f #5 (1)\n: 5\t7\n< 5\t7\n= 1\tA.g\n> 9\tA.g #9 (1)\n: 9\t7\n< 9\t7\n= 2\tA.h\n> 0\tA.h #0 (1)\n: 0\t7\n< 0\t7\n",
        );
        let mut ran = Reader::default();
        not_leans_own(&ends, &alone.code, &mut ran);
        let d = differences(&ran.code, &ran.side);
        assert_eq!(d.keys().collect::<Vec<_>>(), ["A.f", "A.h"]);
        assert!(d["A.f"].len() == 1 && d["A.f"][0].contains("#5 (Lean's code by itself"));
        assert!(d["A.f"][0].contains("c.rs:1:1"));
    }

    /// spec 040 FR126: of the names that have a Rust function, a run says how many it doesn't ask, by why, and which
    /// got few of the answers that it asked for.
    #[test]
    fn what_is_not_asked_is_said() {
        let ports = ["A.f", "A.g", "A.h", "B.i", "C.j"].map(String::from).into();
        let all =
            "A.f\n- A.g\tinput or output\n- A.h\tinput or output\n- X.y\tunsafe\n# 3\tunsafe\n";
        assert_eq!(parse_names(all, "").0, ["A.f"]);
        let said = not_called(all, &ports, 1, "");
        assert!(
            said.starts_with("of 5 names that have a Rust function 1 are asked"),
            "{said}"
        );
        assert!(said.contains("    2  input or output") && !said.contains("unsafe"));
        assert!(said.contains("    2  not a definition of these modules"));
        assert!(not_called(all, &ports, 1, "A.").starts_with("of 3 names"));
        let n = |l: &[(&str, usize)]| l.iter().map(|(f, n)| (f.to_string(), *n)).collect();
        let planned = n(&[("A.f", 200), ("A.g", 200), ("A.h", 4), ("B.i", 200)]);
        let answers = n(&[("A.f", 200), ("A.g", 3), ("A.h", 4)]);
        assert_eq!(few(&planned, &answers), ["A.g (3)"]);
    }

    /// spec 040 FR126: a function is called when Lean's code answers one of its calls, the same as the function or
    /// not; each other has a reason; what isn't shown is counted by function.
    #[test]
    fn what_the_runs_say_is_summed_up() {
        let names = ["A.f", "A.g", "A.h", "A.i"].map(String::from);
        let text = "= 0\tA.f\n+ 0\t\n+ 1\t\n? 1\ta state\n= 1\tA.g\n> 0\tA.g #0 (1)\n: 0\t2\n< 0\t3\n= 2\tA.h\n! 2\tno value: B\n= 3\tA.i\n";
        let mut sum = Sum::default();
        let said = |text: &str| Ran {
            ran: read(text),
            unanswered: 1,
            late: vec![("A.f".into(), 7)],
        };
        sum.add(&names, "Nat", said(text));
        assert_eq!((sum.answered, sum.unanswered, sum.late["A.f"]), (3, 1, 1));
        assert_eq!(sum.called, ["A.f", "A.g"].map(String::from).into());
        assert_eq!(sum.left_out["A.h"], "no value: B");
        assert_eq!(sum.left_out["A.i"], "Lean's code answers none of its calls");
        assert_eq!(sum.in_part["a state"].len(), 1);
        assert_eq!(sum.wrong.len(), 1);
        assert!(sum.wrong["A.g"][0].contains("Lean's code: 2\n    the Rust:    3"));
        // (called for one type, it's called)
        sum.add(&names, "String", said("= 3\tA.i\n+ 0\t\n"));
        assert_eq!(sum.left_out.len(), 1);
    }

    /// spec 040 FR126: a function that differs, or isn't compared, has to be listed, and a listed one has to differ
    /// or be out of reach.
    #[test]
    fn the_list_is_what_a_run_finds() {
        let known = parse_list("x", "= a\nA.f\nA.g\n~ b\nA.h\n? c\nB.f\nB.g\n").unwrap();
        let wrong = |fs: &[&str]| -> BTreeMap<String, Vec<String>> {
            let one = |f: &&str| (f.to_string(), vec!["(1)".to_string()]);
            fs.iter().map(one).collect()
        };
        let out = |fs: &[&str]| -> BTreeMap<String, String> {
            let one = |f: &&str| (f.to_string(), "no value".to_string());
            fs.iter().map(one).collect()
        };
        let called =
            |fs: &[&str]| -> BTreeSet<String> { fs.iter().map(|f| f.to_string()).collect() };
        let new = |w: &[&str], o: &[&str]| not_listed(&known, &wrong(w), &out(o));
        assert_eq!(new(&["A.f", "A.h"], &["B.f"]), (vec![], vec![]));
        assert_eq!(new(&[], &["A.h"]), (vec![], vec![]));
        assert_eq!(new(&["A.f", "B.f"], &["A.g"]).0.len(), 2);
        // (what a slow machine gave up is no fault, one of the list or not)
        let slow = BTreeMap::from([("C.f".to_string(), NO_ANSWER.to_string())]);
        let said = not_listed(&known, &wrong(&[]), &slow);
        assert_eq!(said, (vec![], vec!["C.f".to_string()]));
        let all = called(&["A.f", "A.g", "A.h"]);
        assert!(listed_in_vain(&known, &wrong(&["A.f", "A.g"]), &all).is_empty());
        let more = called(&["A.f", "A.g", "A.h", "B.g"]);
        let vain = listed_in_vain(&known, &wrong(&["A.f"]), &more);
        assert_eq!(vain.keys().collect::<Vec<_>>(), ["A.g", "B.g"]);
        // (the list without them)
        let text = "# x\n\n= a\nA.f\nA.g\n\n~ b\nA.g @ 4.33.1 4.36.0\n\n? c\nB.g\n";
        let left = "# x\n\n= a\nA.f\n\n~ b\nA.g @ 4.33.1\n";
        assert_eq!(without(text, "4.36.0", &vain), left);
        assert!(not_compared(&known, &out(&["B.f", "B.g"])).contains("2  c: B.f, B.g"));
    }
}
