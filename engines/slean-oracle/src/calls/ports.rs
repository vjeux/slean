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
    run: include_str!("../../data/ports-ways.lean"),
};
/// The same for Lake's functions, with values of Lake's own.
const LAKES: Program<'_> = Program {
    run: include_str!("../../data/ports-lake.lean"),
    ..PROGRAM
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
/// right answer; and far inside of an answer. Then where only a program with threads can ask (another answer, an end, one behind right answers, a call that never
/// comes back, something broken), an end that looks as if all was well, an answer beside the time, a function that's found by its name in C, one that only a
/// written way asks. Then two where Lean's code itself says now this and now that, an answer that it never gives and an end of the process, in the first run alone,
/// and an end behind the last of a function's calls. A run that doesn't find each of them has compared nothing.
const PLANTED: [&str; 52] = [
    "Calls.Planted.astray",
    "Calls.Planted.endsBeside",
    "Calls.Planted.breaksBehind",
    "Calls.Planted.errsAlone",
    "Calls.Planted.ends",
    "Calls.Planted.endsLater",
    "Calls.Planted.hangs",
    "Calls.Planted.breaksAlone",
    "Calls.Planted.leaves",
    "Calls.Planted.strays",
    "Calls.Planted.named",
    "Calls.Planted.byWay",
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

/// What the program has that can't be compared, and why: a run that compares it, or that finds another reason, has compared nothing either.
const NOT_COMPARED: [(&str, &str); 3] = [
    ("Calls.Planted.tosses", EACH_TIME),
    ("Calls.Planted.tossesAloud", EACH_TIME),
    ("Calls.Planted.lostWay", NO_TERM),
];

/// What the program has that's right, and only late the first time that it's asked, among many and by itself: a run in which one of them differs, or isn't
/// compared, would say that of others on a slow machine.
const SLOW_ONCE: [&str; 2] = ["Calls.Planted.slow", "Calls.Planted.slowAlone"];

/// Whether `f` is one of the program's own functions.
fn planted(f: &str) -> bool {
    f.starts_with("Calls.Planted.")
}

/// The least number of answers that a whole run compares, of Lean's library and of Lake's.
const LEAST: usize = 2_000_000;
const LAKES_LEAST: usize = 150_000;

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

/// How many calls a function gets in a program of its own ([`alone`]), and how many of these run at once.
const ALONE_CALLS: usize = 60;
const ALONE_AT_ONCE: usize = 24;
const ALONE_THREADS: usize = 4;
/// What a call may take there: these elaborate commands, or wait for tasks of their own.
const ALONE_LIMITS: Limits = Limits {
    time: Duration::from_secs(10),
    memory_kb: 4 * LIMITS.memory_kb,
};

const NO_ANSWER: &str = "Lean's code answers none of its calls";
/// The same of a function that is called by a way that's written down for it: that's no slow machine's fault, but the way's.
const NO_ANSWER_BY_A_WAY: &str =
    "Lean's code answers none of its calls, which are made by a way that is written down for it";
/// All of its calls go by the time, or by an address: whatever the function says, there's nothing to compare it with.
const EACH_TIME: &str = "Lean's code says something else each time";
/// `data/ports.lean`, `waysOf`.
const NO_TERM: &str = "a way that is written down for it is no term";

/// `modules` in the parts that are asked by a program each: `lean` hides Lake's Rust from the files that it runs, so for its functions the
/// program goes another way (`true`).
fn parted(modules: &str) -> Vec<(String, bool)> {
    let is_lakes = |m: &&str| m.split('.').next() == Some("Lake");
    let (lakes, others): (Vec<&str>, Vec<&str>) = modules.split(',').partition(is_lakes);
    [(others, false), (lakes, true)]
        .into_iter()
        .filter(|(m, _)| !m.is_empty())
        .map(|(m, lakes)| (m.join(","), lakes))
        .collect()
}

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
    let one = opts.call.as_deref().map(named).transpose()?;
    let dir = work.join("ports");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let id = slean.id.hex();
    let ours = |tool: &str| sleans(slean, tool, &dir);
    let lib = slean.bin.with_file_name("").join("../lib/lean");
    let mut sum = Sum::default();
    let mut found = 0;
    let mut all_names = String::new();
    for (modules, lakes) in parted(&opts.modules) {
        let made_of = if lakes { &LAKES } else { &PROGRAM };
        let program = compiled(made_of, &ours, &dir, &id, &modules)?;
        let load = format!("--load-dynlib={}", program.cwd.join(LIBRARY).display());
        let mut program = program.arg(load);
        if lakes {
            // (its initializers set its constants)
            let plugin = lib.join(format!(
                "libLake_shared.{}",
                std::env::consts::DLL_EXTENSION
            ));
            program = program.arg(format!("--plugin={}", plugin.display()));
        }
        let mut key = KeyBuilder::new("ports-list");
        made_of.key(&mut key);
        key.str(&id).str(&modules);
        let list = dir.join(format!("names-{}.txt", &key.finish().hex()[..24]));
        let all = listed(&program, &list, &modules, opts.rerun)?;
        let (mut names, _) = parse_names(&all, &opts.filter);
        names.retain(|n| ports.contains(n));
        if let Some((ty, f, n)) = one {
            if planted(f) || names.iter().any(|name| name == f) {
                return one_call(&program, &dir, (ty, f, n), opts);
            }
            continue;
        }
        all_names.push_str(&all);
        found += names.len();
        if names.is_empty() && !opts.filter.is_empty() {
            // (none here: nothing to ask, and the other part may have it)
            continue;
        }
        let own = PLANTED.into_iter().chain(NOT_COMPARED.map(|(f, _)| f));
        let own = own.chain(SLOW_ONCE);
        names.splice(0..0, own.map(String::from));
        // (what elaborates comes last in the library and takes longest: begun first, it holds nobody up at the end)
        names.reverse();
        // (each part by itself: what one of them has compared, or couldn't, says nothing of the other's functions)
        let mut part = Sum::default();
        for ty in &opts.types {
            part.add(&names, ty, both(&program, &dir, &names, (ty, opts))?);
            // (a program that is one of many has no threads: what waits for a task gives no answer there)
            // (the program's own functions need it once: one of them never comes back)
            let first = opts.types.first() == Some(ty);
            let without: Vec<String> = (part.left_out.iter())
                .filter(|(f, why)| by_the_machine(why) && (first || !planted(f)))
                .map(|(f, _)| f.clone())
                .collect();
            part.add(&without, ty, alone(&program, &dir, &without, (ty, opts))?);
            eprintln!(
                "  ports: {modules}: {ty}: {} s",
                started.elapsed().as_secs()
            );
        }
        let missed: Vec<&str> = (PLANTED.into_iter())
            .filter(|f| part.wrong.remove(*f).is_none())
            .collect();
        if !missed.is_empty() {
            return Err(format!(
                "ports: {modules}: {} wrong on purpose (data/ports.lean) and not found: nothing was compared",
                missed.join(", ")
            ));
        }
        for f in SLOW_ONCE {
            let differs = part.wrong.get(f).map(|t| t[0].clone());
            if differs.is_some() || !part.called.contains(f) {
                return Err(format!(
                    "ports: {modules}: {f} is right, and only late the first time (data/ports.lean), and the run says of it: {}",
                    differs.as_deref().unwrap_or("it's not compared")
                ));
            }
        }
        part.called.retain(|f| !planted(f));
        for (f, why) in NOT_COMPARED {
            let said = part.left_out.remove(f);
            if !said.as_ref().is_some_and(|w| w.starts_with(why)) {
                return Err(format!(
                    "ports: {modules}: {f} can't be compared on purpose (data/ports.lean: {why}), and the run says of it: {}",
                    said.as_deref().unwrap_or("it's compared")
                ));
            }
        }
        let least = if lakes { LAKES_LEAST } else { LEAST };
        let answered = part.answered;
        if opts.whole && answered < least {
            return Err(format!(
                "ports: {modules}: {answered} answers compared: too few"
            ));
        }
        sum.join(part);
    }
    crate::run::some_are_asked(
        "function (a module's name is no part of its own)",
        found,
        one.map_or(&opts.filter, |(_, f, _)| f),
    )?;
    let elsewhere = not_called(&all_names, ports, found, &opts.filter);
    let Sum {
        called,
        left_out,
        answered,
        unanswered,
        varies,
        in_part,
        mut wrong,
        late,
        stopped,
        planned,
        answers,
    } = sum;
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
    }
    // (all of them, for whoever looks into it)
    let all: String = (wrong.iter())
        .map(|(f, texts)| format!("{f}: {} calls\n  {}\n", texts.len(), texts.join("\n  ")))
        .chain((left_out.iter()).map(|(f, why)| format!("{f}: not compared: {why}\n")))
        .collect();
    let report = work.join("ports-differences.txt");
    std::fs::write(&report, all).map_err(|e| format!("{}: {e}", report.display()))?;
    let why = format!(
        "{elsewhere}\n{}\n{}\nthe same answers, and something else on standard error (a panic that one of the two reports): {}\nfewer than {FEW} answers, though more were asked for: {}\nnot compared this time: {}\ncalls that Lean's code answers and the function itself doesn't in {} s, so that nobody knows: {}\nnot asked all calls, since the program ended between two of them, as it does with Lean's code alone, or was late there: {}\nby an address or the time, Lean's code itself says something else the second time: {}\n{}",
        listed_reasons(&known.differ, &wrong),
        not_compared(&known, &left_out),
        (prints.iter().map(|(f, n)| format!("{f} ({n})")))
            .collect::<Vec<_>>()
            .join(", "),
        few(&planned, &answers).join(", "),
        slow.join(", "),
        5 * LIMITS.time.as_secs(),
        (late.iter().filter(|(f, _)| !planted(f)))
            .map(|(f, n)| format!("{f} ({n})"))
            .collect::<Vec<_>>()
            .join(", "),
        Vec::from_iter(stopped.into_iter().filter(|f| !planted(f))).join(", "),
        Vec::from_iter(varies.into_iter().filter(|f| !planted(f))).join(", "),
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
    /// Why the others aren't. (One that Lean's code gives no answer of twice isn't either: whatever it says can be right by chance.)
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
    /// The functions that weren't asked all calls ([`Ran::stopped`]).
    stopped: BTreeSet<String>,
    /// How many calls each function with parameters was to get, and how many answers of each were compared.
    planned: BTreeMap<String, usize>,
    answers: BTreeMap<String, usize>,
}

/// What stands before what a call prints, behind its answer.
const PRINTS: &str = "; it prints: ";

/// What stands before a function's answer when another time it gave Lean's code's (`data/ports.lean`).
const ANOTHER_TIME: &str = "(another time as Lean's code) ";
/// And how what stands there begins and ends where Lean's code gives several answers, and never this one.
const NEVER_THIS: (&str, &str) = ("(Lean's code gives ", " tries, and never this) ");

/// The answer of a function without what's said of it before it.
fn as_it_was_said(answer: &str) -> &str {
    let several = answer.strip_prefix(NEVER_THIS.0);
    let several = several.and_then(|a| Some(a.split_once(NEVER_THIS.1)?.1));
    several.unwrap_or_else(|| answer.strip_prefix(ANOTHER_TIME).unwrap_or(answer))
}

/// Whether the two answers in the text of a difference are the same but for what the call prints.
fn prints_alone(text: &str) -> bool {
    let answer = |of: &str| {
        let l = text.lines().find_map(|l| l.trim_start().strip_prefix(of))?;
        let l = as_it_was_said(l.trim_start());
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
        .filter(|(f, n)| **n >= FEW && (1..FEW).contains(&of(f)) && !planted(f))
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
    /// What another part's program says, too, of functions of its own.
    fn join(&mut self, part: Sum) {
        self.called.extend(part.called);
        self.left_out.extend(part.left_out);
        self.answered += part.answered;
        self.unanswered += part.unanswered;
        self.varies.extend(part.varies);
        for (what, of) in part.in_part {
            self.in_part.entry(what).or_default().extend(of);
        }
        self.wrong.extend(part.wrong);
        self.late.extend(part.late);
        self.stopped.extend(part.stopped);
        self.planned.extend(part.planned);
        self.answers.extend(part.answers);
    }

    fn add(&mut self, names: &[String], ty: &str, said: Ran) {
        let Ran {
            ran,
            unanswered,
            late,
            stopped,
        } = said;
        self.unanswered += unanswered;
        self.stopped.extend(stopped);
        for (f, _) in late {
            *self.late.entry(f).or_default() += 1;
        }
        for f in names {
            let of = ran.code.calls.range((f.clone(), 0)..);
            let of = of.take_while(|(k, _)| k.0 == *f);
            if of.clone().any(|(_, (_, s))| *s == Said::Varies) {
                self.varies.insert(f.clone());
            }
            let n = |s: &dyn Fn(&Said) -> bool| of.clone().filter(|(_, (_, said))| s(said)).count();
            let steady =
                ran.same.get(f).copied().unwrap_or(0) + n(&|s| matches!(s, Said::Answer(_)));
            let varying = n(&|s| *s == Said::Varies);
            if steady > 0 {
                self.answered += steady + varying;
                *self.answers.entry(f.clone()).or_default() += steady + varying;
                self.called.insert(f.clone());
                continue;
            }
            let why = match ran.code.left_out.get(f) {
                _ if varying > 0 => EACH_TIME,
                Some(why) => why,
                None if ran.by_a_way.contains(f) => NO_ANSWER_BY_A_WAY,
                None => NO_ANSWER,
            };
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
    /// The functions whose program ended, or was late, between two calls, as it does with Lean's code alone ([`not_leans_own`]).
    stopped: Vec<String>,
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
    let (mut ran, mut ends) = first;
    let of_code = |e: &&End| e.who == "code" && !e.given_up();
    let unanswered = ends.iter().filter(of_code).count();
    let (time, memory_kb) = (5 * LIMITS.time, 2 * LIMITS.memory_kb);
    let limits = Limits { time, memory_kb };
    let again = to_ask_again(&ran, &ends);
    let mut late = Vec::new();
    if !again.is_empty() {
        let (second, later) = ask(program, dir, &again, (ty, opts), ("whole", limits))?;
        late = take_second(&mut ran, &ends, (second, &later));
        ends.extend(later);
    }
    let in_code: BTreeSet<String> = ends
        .iter()
        .filter(|e| e.how == "ended" && e.who != "itself")
        .map(|e| e.function.clone())
        .collect();
    let mut alone = Reader::default();
    if !in_code.is_empty() {
        let in_code: Vec<String> = in_code.into_iter().collect();
        alone = ask(program, dir, &in_code, (ty, opts), ("alone", limits))?.0;
    }
    let stopped = not_leans_own(&ends, &alone.code, &mut ran);
    Ok(Ran {
        ran,
        unanswered,
        late,
        stopped,
    })
}

/// The functions to ask once more, with more time and memory: those that differ, and those in whose own calls the process ended or was late.
fn to_ask_again(ran: &Reader, ends: &[End]) -> Vec<String> {
    let mut again: BTreeSet<String> = differences(&ran.code, &ran.side).into_keys().collect();
    let own = ends.iter().filter(|e| e.who == "itself");
    again.extend(own.map(|e| e.function.clone()));
    again.into_iter().collect()
}

/// What `second`, the second run of the functions that [`to_ask_again`] names, with more time and memory, says beside the first, `ran`; `ends`, `later`: how the
/// programs of the two ended. Returns the calls that Lean's code answers and of whose answer by the function nobody knows: it didn't come in time, or in the
/// memory that there was, neither time or the second time alone.
///
/// A call is as Lean's code only where each answer that the function gave it, in either run, is one that this code gave, and where the process ended in the
/// function's own turn neither time ([`own_ends`]). The limits are ours: what one run had no time or memory for is as the other one says.
fn take_second(
    ran: &mut Reader,
    ends: &[End],
    (second, later): (Reader, &[End]),
) -> Vec<(String, usize)> {
    let mut late = never_answered(ends, &second);
    let cut_short: BTreeSet<(String, usize)> = ends.iter().filter_map(End::cut_short).collect();
    for call in &cut_short {
        ran.code.calls.remove(call);
        ran.side.calls.remove(call);
    }
    let now = later.iter().filter_map(End::cut_short);
    let now: BTreeSet<_> = now.filter(|c| !cut_short.contains(c)).collect();
    for (call, said) in second.code.calls.iter().filter(|(c, _)| !now.contains(c)) {
        let its = second.side.calls.get(call);
        // (a call that the first run found to be the same is counted, and not written)
        let is_there = ran.code.calls.contains_key(call) || cut_short.contains(call);
        if !is_there && (its == Some(said) || said.1 == Said::Varies) {
            continue;
        }
        let of_leans = match whose(call, ran, &second) {
            Whose::First => continue,
            Whose::Second => said.1.clone(),
            Whose::Leans => Said::Varies,
        };
        let its = its.map(|i| (call.clone(), i.clone()));
        ran.side.calls.extend(its);
        let said = (said.0.clone(), of_leans);
        ran.code.calls.insert(call.clone(), said);
    }
    own_ends(ends, ran);
    own_ends(later, ran);
    late.extend(now);
    late
}

/// Which run's word stands for a call, or that all that the function said is what Lean's code itself says, now this and now that.
enum Whose {
    First,
    Second,
    Leans,
}

/// An answer of the function that Lean's code gave in neither run stands, the first run's before the second's.
fn whose(call: &(String, usize), first: &Reader, second: &Reader) -> Whose {
    let answer = |s: &'_ Side| match s.calls.get(call) {
        Some((_, Said::Answer(a))) => Some(as_it_was_said(a).to_string()),
        _ => None,
    };
    let leans = |r: &Reader| -> Vec<String> {
        match r.code.calls.get(call) {
            // (the function's own answer was one of them)
            Some((_, Said::Varies)) => (r.said_first.get(call).cloned().into_iter())
                .chain(answer(&r.side))
                .collect(),
            _ => answer(&r.code).into_iter().collect(),
        }
    };
    let (one, other) = (leans(first), leans(second));
    let is_right = |r: &Reader| {
        let its = answer(&r.side);
        its.is_some_and(|a| one.contains(&a) || other.contains(&a))
    };
    match (one.is_empty(), other.is_empty()) {
        (_, true) => Whose::First,
        (true, false) => Whose::Second,
        _ if !is_right(first) => Whose::First,
        _ if !is_right(second) => Whose::Second,
        _ => Whose::Leans,
    }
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

/// Each end of the process in a call of the function itself is a difference, whatever either run says of the call besides: a function that writes where it
/// shouldn't ends the process or doesn't, as it comes. (Lean's code had answered that call.)
fn own_ends(ends: &[End], ran: &mut Reader) {
    let own = |e: &&End| e.who == "itself" && e.how == "ended";
    for e in ends.iter().filter(own) {
        let Some(c) = e.call else { continue };
        let call = (e.function.clone(), c);
        let stands = |s: &Side| match s.calls.get(&call) {
            Some((_, Said::Ended | Said::EndedAt(_))) => true,
            _ => false,
        };
        let differs = matches!(ran.code.calls.get(&call), Some((_, Said::Answer(_))));
        if !(differs && stands(&ran.side)) {
            let why = "another time it doesn't end there, or isn't asked";
            end_counts(ran, &e.function, c, e.place.as_ref(), why);
        }
    }
}

/// The calls of the functions themselves that were late, or took too much memory, and that the second run, with five times the time, answers
/// neither: it had given the function up, or gave it up there.
fn never_answered(ends: &[End], second: &Reader) -> Vec<(String, usize)> {
    let calls = ends.iter().filter_map(End::cut_short);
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
///
/// An end between two calls counts as well, where that code by itself comes past it. Returns the functions of the others, and of those where the program was late
/// there: no call behind it was made, and none of the run's other lines says so.
fn not_leans_own(ends: &[End], alone: &Side, ran: &mut Reader) -> Vec<String> {
    let mut stopped = Vec::new();
    for e in ends.iter().filter(|e| e.who != "itself" && !e.given_up()) {
        let f = &e.function;
        let from = e.call.or(e.behind.map(|c| c + 1)).unwrap_or(0);
        let calls = alone.calls.range((f.clone(), from)..);
        let mut calls = calls.take_while(|((g, _), _)| g == f);
        let (at, why) = match e.call {
            Some(c) => {
                let said = alone.calls.get(&(f.clone(), c));
                let answers = matches!(said, Some((_, Said::Answer(_) | Said::Varies)));
                (answers.then_some(c), "answers that one")
            }
            None => {
                let began = calls.next().map(|((_, c), _)| *c);
                let to_its_end = !alone.left_out.contains_key(f);
                (began.or(to_its_end.then_some(from)), "goes on there")
            }
        };
        match at {
            Some(c) if e.how == "ended" => {
                let who = match e.call.or(e.behind) {
                    Some(_) => "the function broke something before",
                    None => {
                        "it, or the function that this program asked before it, broke something"
                    }
                };
                let why = format!("Lean's code by itself {why}: {who}");
                end_counts(ran, f, c, e.place.as_ref(), &why);
            }
            _ if e.call.is_none() => stopped.push(f.clone()),
            _ => {}
        }
    }
    stopped
}

/// A program that ended, was late with a call or took too much memory; `who` was asked then: Lean's `code`, or the
/// function `itself`.
#[derive(Debug)]
struct End {
    function: String,
    /// None: between two calls, or before the first one.
    call: Option<usize>,
    /// Then the last one that was done, where the program said which.
    behind: Option<usize>,
    who: String,
    how: String,
    /// Where in slean's sources, if its report says so.
    place: Option<String>,
}

impl End {
    /// How a program that asked `f` alone ended (`cut`, by [`call`]); `ran`: what it had said by then. Where Lean's code had answered the call, it was the function's
    /// turn.
    fn of(f: &str, ran: &Reader, (_, call, how): Cut) -> End {
        let answered = |c| {
            let said = ran.code.calls.get(&(f.to_string(), c));
            said.is_some_and(|(_, s)| matches!(s, Said::Answer(_)))
        };
        let who = match call {
            None => "-",
            Some(c) if answered(c) => "itself",
            Some(_) => "code",
        };
        let done = ran.code.calls.keys().filter(|(g, _)| g == f);
        End {
            function: f.to_string(),
            call,
            behind: done.map(|(_, c)| *c).max().filter(|_| call.is_none()),
            who: who.to_string(),
            how: how.to_string(),
            place: None,
        }
    }

    /// The call of the function itself that our own limits ended.
    fn cut_short(&self) -> Option<(String, usize)> {
        let ours = self.who == "itself" && matches!(&self.how[..], "late" | "memory");
        ours.then_some((self.function.clone(), self.call?))
    }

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
            behind: None,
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
    let (wrote, ended) = crowd(program, dir, names, (ty, opts), (how, limits), "")?;
    let mut ran = Reader::default();
    for text in &wrote {
        for l in text.lines() {
            if let Some((f, call)) = another_s(&ran, l) {
                return Err(format!(
                    "{}: a call of another function where {f} is asked, so two programs wrote it: {call}",
                    program.display()
                ));
            }
            ran.line(l);
        }
        ran.at = None;
    }
    let ends = parse_ends(&ended, names);
    take_ends(&mut ran, &ends);
    Ok((ran, ends))
}

/// The programs of [`ask`], which make no call that `skip` names: what each of them wrote, and how those ended that didn't come to their end.
fn crowd(
    program: &Spec,
    dir: &Path,
    names: &[String],
    (ty, opts): (&str, &Options),
    (how, limits): (&str, Limits),
    skip: &str,
) -> Result<(Vec<String>, String), String> {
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
    let skip = write("skip", skip.into())?;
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
        return Err(format!(
            "{} (`{how}`): {}, with {jobs} programs that may hold {megabytes} MiB each: {last}",
            spec.display(),
            o.exit
        ));
    }
    let read = |name: String| {
        let p = dir.join(name);
        // (what a function prints itself need not be text)
        let text = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        Ok::<_, String>(String::from_utf8_lossy(&text).into_owned())
    };
    let wrote = (0..jobs).map(|k| read(format!("out.{k}")));
    let wrote = wrote.collect::<Result<_, _>>()?;
    let ended = read("ended".into())?;
    let _ = std::fs::remove_dir_all(&dir);
    Ok((wrote, ended))
}

/// Where the line `l` is a call of another function than the one that `ran` is at: that one, and the call.
fn another_s(ran: &Reader, l: &str) -> Option<(String, String)> {
    let Some(super::Line::Call(_, call)) = super::parse(l) else {
        return None;
    };
    let (_, f) = ran.at.as_ref()?;
    let its = call
        .strip_prefix(f.as_str())
        .is_some_and(|c| c.starts_with(" #"));
    (!its).then(|| (f.clone(), call.chars().take(200).collect()))
}

/// The calls of a run of one function alone that Lean's code answers, and the function itself otherwise, or not in the time or the memory that it had: by index (0)
/// and number. (Where the process ended, no second run says more.)
fn in_doubt(ran: &Reader, ends: &[End]) -> BTreeSet<(usize, usize)> {
    let ended = |c: usize| ends.iter().any(|e| e.call == Some(c) && e.how == "ended");
    let answered = ran.code.calls.iter();
    answered
        .filter(|(call, said)| {
            let itself = ran.side.calls.get(call);
            matches!(said.1, Said::Answer(_)) && itself != Some(said) && !ended(call.1)
        })
        .map(|((_, c), _)| (0, *c))
        .collect()
}

/// Each of `names` in a program of its own, which has threads: the functions that gave no answer among many. Both answers are written before the next call, so that
/// an end of the function's own, or a call that it never comes back from, is known as one, as in [`both`]; those are asked once more, too.
fn alone(
    program: &Spec,
    dir: &Path,
    names: &[String],
    (ty, opts): (&str, &Options),
) -> Result<Ran, String> {
    let dir = dir.join(format!("{}-alone", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let threads = ALONE_THREADS.to_string();
    let program = (program.clone().arg(format!("-j{threads}"))).env("LEAN_NUM_THREADS", threads);
    let asked = Asked {
        how: "whole",
        ty,
        calls: opts.calls.min(ALONE_CALLS),
        seed: opts.seed,
    };
    let one = |i: usize, f: &String| -> Result<Ran, String> {
        let names = std::slice::from_ref(f);
        let ask = |stem: &str, asked, calls, limits| -> Result<(Reader, Vec<End>), String> {
            let stem = format!("{stem}-{i}");
            let (ran, cuts) = call(&program, &dir, &stem, asked, names, calls, limits)?;
            let ends = cuts.into_iter().map(|c| End::of(f, &ran, c)).collect();
            Ok((ran, ends))
        };
        let all = BTreeSet::new();
        let all = Calls::But(&all);
        let (mut ran, mut ends) = ask("first", asked, all, ALONE_LIMITS)?;
        let unanswered = ends.iter().filter(|e| e.who == "code").count();
        let again = in_doubt(&ran, &ends);
        let mut late = Vec::new();
        if !again.is_empty() {
            let (time, memory_kb) = (3 * ALONE_LIMITS.time, 2 * ALONE_LIMITS.memory_kb);
            let limits = Limits { time, memory_kb };
            let (second, later) = ask("second", asked, Calls::Only(&again), limits)?;
            late = take_second(&mut ran, &ends, (second, &later));
            ends.extend(later);
        }
        let mut code = Reader::default();
        if (ends.iter()).any(|e| e.how == "ended" && e.who != "itself") {
            let how = "alone";
            code = ask("code", Asked { how, ..asked }, all, ALONE_LIMITS)?.0;
        }
        let stopped = not_leans_own(&ends, &code.code, &mut ran);
        Ok(Ran {
            ran,
            unanswered,
            late,
            stopped,
        })
    };
    let ran = many(opts.jobs, names.len(), |i| one(i, &names[i]));
    let _ = std::fs::remove_dir_all(&dir);
    let mut all = Ran {
        ran: Reader::default(),
        unanswered: 0,
        late: vec![],
        stopped: vec![],
    };
    for r in ran? {
        all.ran.join(r.ran);
        all.unanswered += r.unanswered;
        all.late.extend(r.late);
        all.stopped.extend(r.stopped);
    }
    Ok(all)
}

/// What `ask` gives for each number below `n`, in their order, [`ALONE_AT_ONCE`] at once at most.
fn many<T: Send>(
    jobs: crate::room::AtOnce,
    n: usize,
    ask: impl Fn(usize) -> Result<T, String> + Sync,
) -> Result<Vec<T>, String> {
    let room = jobs.now(n);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done = std::sync::Mutex::new(BTreeMap::new());
    std::thread::scope(|s| {
        for _ in 0..room.at_once.min(ALONE_AT_ONCE) {
            s.spawn(|| {
                while let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
                    && i < n
                {
                    let said = ask(i);
                    done.lock().unwrap().insert(i, said);
                }
            });
        }
    });
    done.into_inner().unwrap().into_values().collect()
}

/// A call as a difference names it, `[TYPE] FUNCTION #N`, whatever stands behind that.
fn named(call: &str) -> Result<(&str, &str, usize), String> {
    let parts = || {
        let (ty, rest) = call.trim().strip_prefix('[')?.split_once("] ")?;
        // (a part of a name in `«…»` may have anything in it)
        let outside = |at: &usize| {
            let count = |c: char| rest[..*at].matches(c).count();
            count('«') == count('»')
        };
        let at = rest.match_indices(" #").map(|(at, _)| at).find(outside)?;
        let n = rest[at + 2..].split(|c: char| !c.is_ascii_digit()).next()?;
        Some((ty, &rest[..at], n.parse().ok()?))
    };
    parts().ok_or_else(|| {
        format!("--call {call}: a call as a difference names it, such as `[close Nat] Nat.add #82`")
    })
}

/// How many programs of each kind [`one_call`] asks.
const PROGRAMS: usize = 60;

/// One call, asked by [`PROGRAMS`] programs with threads, as [`alone`] has them, and as many without, as [`ask`] has them: how often Lean's code and the
/// function give which answer, each asked first. An error if the function gives one that this code gives in none of them, or none in a program where this code
/// gives one. (An answer can go by the time or by an address, and what waits for a task gives another one in a program without threads: from one program with
/// one answer nobody can say which it is.)
fn one_call(
    program: &Spec,
    dir: &Path,
    (ty, f, n): (&str, &str, usize),
    opts: &Options,
) -> Result<String, String> {
    let call = (f.to_string(), n);
    let own = dir.join(format!("{}-one", std::process::id()));
    std::fs::create_dir_all(&own).map_err(|e| format!("{}: {e}", own.display()))?;
    let threads = ALONE_THREADS.to_string();
    let with = (program.clone().arg(format!("-j{threads}"))).env("LEAN_NUM_THREADS", threads);
    let asked = Asked {
        how: "whole",
        ty,
        calls: opts.calls,
        seed: opts.seed,
    };
    let with = many(opts.jobs, PROGRAMS, |i| {
        let (only, names) = (BTreeSet::from([(0, n)]), [call.0.clone()]);
        let calls = Calls::Only(&only);
        let ran = super::call(
            &with,
            &own,
            &i.to_string(),
            asked,
            &names,
            calls,
            ALONE_LIMITS,
        )?;
        Ok(ran.0)
    });
    let _ = std::fs::remove_dir_all(&own);
    let names = vec![call.0.clone(); PROGRAMS];
    let only: String = (0..PROGRAMS).map(|i| format!("only {i} {n}\n")).collect();
    let (wrote, _) = crowd(
        program,
        dir,
        &names,
        (ty, opts),
        ("whole", ALONE_LIMITS),
        &only,
    )?;
    let without = wrote.iter().flat_map(|text| each_question(text)).collect();
    let ran = [("with threads", with?), ("without", without)];
    // (one that ended in the call is asked no more, and the one after it has none to make)
    let said = ran.each_ref().map(|(how, ran)| {
        let said = ran.iter().filter_map(|ran| first_answers(ran, &call));
        (*how, said.collect::<Vec<_>>())
    });
    let Some((args, _)) = said.iter().find_map(|(_, said)| said.first()) else {
        let left_out = ran.iter().flat_map(|(_, ran)| ran);
        let why = left_out.filter_map(|ran| ran.code.left_out.get(f)).next();
        let why = why.map_or("it has no such call", String::as_str);
        return Err(format!("[{ty}] {f} #{n}: not asked: {why}"));
    };
    let of = |who: usize| {
        let said = said.iter().flat_map(|(_, said)| said);
        said.map(move |(_, its)| its[who].as_str())
    };
    let mut answers: Vec<&str> = Vec::new();
    for answer in of(0).chain(of(1)) {
        if !answers.contains(&answer) {
            answers.push(answer);
        }
    }
    let number = |answer: &str| 1 + answers.iter().position(|a| *a == answer).unwrap_or(0);
    let mut out = format!("[{ty}] {args}\n");
    for (how, said) in &said {
        let times = |who: usize| {
            let mut times: BTreeMap<usize, usize> = BTreeMap::new();
            for (_, its) in said {
                *times.entry(number(&its[who])).or_default() += 1;
            }
            let times = times
                .iter()
                .map(|(k, times)| format!("answer {k} {times} times"));
            times.collect::<Vec<_>>().join(", ")
        };
        let (n, code, its) = (said.len(), times(0), times(1));
        out += &format!("{n} programs {how}: Lean's code {code}; the Rust {its}\n");
    }
    for (k, answer) in answers.iter().enumerate() {
        out += &format!(
            "answer {}: {}\n",
            k + 1,
            from_where_it_differs(answers[0], answer)
        );
    }
    // (what it prints beside is no part of it; and an end of Lean's code, which waits for a task where there are no threads, excuses none of the function's)
    let alone = |answer: &str| answer.split(PRINTS).next().unwrap_or("").to_string();
    let code: BTreeSet<String> = of(0).map(alone).collect();
    let pairs = said.iter().flat_map(|(_, said)| said).map(|(_, its)| its);
    let is_wrong = |[code_s, its]: &&[String; 2]| match NO_ANSWERS.contains(&its.as_str()) {
        true => !NO_ANSWERS.contains(&code_s.as_str()),
        false => !code.contains(&alone(its)),
    };
    match pairs.filter(is_wrong).map(|[_, its]| its).next() {
        None => Ok(format!(
            "{out}Each answer of the Rust's is one that Lean's code gives, too."
        )),
        Some(its) => Err(format!(
            "{out}Lean's code gives another one than answer {}.",
            number(its)
        )),
    }
}

/// What stands for an answer that there isn't: the process ended, or nothing came in time.
const NO_ANSWERS: [&str; 2] = ["none: the process ended", "none in time"];

/// `answer`, but of one that begins as `first` does for long only what follows that, and where it stands.
fn from_where_it_differs(first: &str, answer: &str) -> String {
    const LIKE: usize = 200;
    let same = first
        .chars()
        .zip(answer.chars())
        .take_while(|(a, b)| a == b)
        .count();
    if first == answer || same < LIKE {
        return answer.to_string();
    }
    let rest: String = answer.chars().skip(same - LIKE / 4).collect();
    format!("as answer 1 up to character {same}: …{rest}")
}

/// What a program of [`crowd`]'s wrote, for each function that it was asked for by itself.
fn each_question(wrote: &str) -> Vec<Reader> {
    let mut all: Vec<Reader> = Vec::new();
    for l in wrote.lines() {
        if l.starts_with("= ") {
            all.push(Reader::default());
        }
        if let Some(ran) = all.last_mut() {
            ran.line(l);
        }
    }
    all
}

/// The arguments of `call`, and what Lean's code and the function said when each was asked first, if this program made the call.
fn first_answers(ran: &Reader, call: &(String, usize)) -> Option<(String, [String; 2])> {
    let ((args, code), (_, its)) = (ran.code.calls.get(call)?, ran.side.calls.get(call)?);
    let text = |said: &Said| match said {
        Said::Answer(a) => as_it_was_said(a).to_string(),
        // (that Lean's code gave the function's answer another time is what these many programs are to say)
        Said::Varies => ran.said_first.get(call).cloned().unwrap_or_default(),
        Said::Ended | Said::EndedAt(_) => NO_ANSWERS[0].to_string(),
        Said::Silent => NO_ANSWERS[1].to_string(),
    };
    Some((args.clone(), [text(code), text(its)]))
}

/// What the reason says of functions any of whose calls may differ now and then: the answer goes by how long something takes, or the difference is known and a run
/// doesn't always have time for the calls that show it.
const ANY_CALL: [&str; 2] = ["by the time that a call takes", "not in every run"];

/// Whether the text of a difference says that Lean's code itself gives several answers there; or that the two differ in what they print alone, or
/// that the function's answer didn't come in time, neither of which is a fault of an answer.
fn goes_by_an_address(text: &str) -> bool {
    let ours = text
        .lines()
        .find_map(|l| l.trim_start().strip_prefix("the Rust:"));
    let ours = ours.map_or("", str::trim_start);
    ours.starts_with(NEVER_THIS.0) || prints_alone(text)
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
        let known = known.differ.get(f.as_str());
        let n = texts.len();
        match known.filter(|r| r.sometimes) {
            None if known.is_none() => {
                out.push(format!("{f}: {n} calls differ, the first:\n  {}", texts[0]));
            }
            // (it goes by an address: that excuses the calls to which Lean's code gives several answers, too, and no others)
            Some(r) if !ANY_CALL.iter().any(|why| r.text.contains(why)) => {
                let same: Vec<&String> = texts.iter().filter(|t| !goes_by_an_address(t)).collect();
                if let Some(first) = same.first() {
                    let n = same.len();
                    out.push(format!("{f}: {n} calls differ where Lean's code says the same each time, the first:\n  {first}"));
                }
            }
            _ => {}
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

/// Why functions aren't compared, in a few words: what stands before the type or the like that a reason names, and those that say the same.
fn in_short(why: &str) -> &str {
    let starts = |s: &[&str]| s.iter().any(|s| why.starts_with(s));
    if starts(&["no value"]) {
        "no value of an argument's type can be made (a promise, an open file, a server's state, …)"
    } else if starts(&["no instance"]) {
        "no instance"
    } else if starts(&["a condition"]) {
        "a condition on the arguments that nothing decides, or that never holds"
    } else if starts(&["no way to show"]) {
        "the answer can't be shown"
    } else if starts(&["given up", "Lean's code answers none"]) {
        "Lean's own code answers no call, or ends the process each time"
    } else if starts(&["'unreachable'"]) || why.contains("its IR body is unreachable") {
        "an option's value, which only Lean's start makes"
    } else if starts(&["Lean has no code", "no code"]) {
        "Lean has no code of it: another function runs in its place"
    } else {
        why
    }
}

/// How many of the functions `left_out` aren't compared by each reason in short, and then their names by the list's reasons.
fn not_compared(known: &List<'_>, left_out: &BTreeMap<String, String>) -> String {
    let mut by: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for f in left_out.keys() {
        if let Some(reason) = known.unseen.get(f.as_str()) {
            by.entry(reason.text).or_default().push(f);
        }
    }
    let mut short: BTreeMap<&str, usize> = BTreeMap::new();
    for (why, of) in &by {
        *short.entry(in_short(why)).or_default() += of.len();
    }
    let mut short: Vec<(&str, usize)> = short.into_iter().collect();
    short.sort_by_key(|(why, n)| (std::cmp::Reverse(*n), *why));
    let counts = short.iter().map(|(why, n)| format!("\n  {n:>5}  {why}"));
    let names = by.iter().map(|(why, of)| {
        let (n, of) = (of.len(), of.join(", "));
        format!("\n  {n:>5}  {why}: {of}")
    });
    format!(
        "not compared, {} in all:{}\nby name:{}",
        by.values().map(Vec::len).sum::<usize>(),
        counts.collect::<String>(),
        names.collect::<String>()
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR126: a call as a difference names it is asked by itself, and of each program what the two said first counts, whatever it says of the
    /// call after that.
    #[test]
    fn one_call_is_asked_as_a_difference_names_it() {
        let is = Ok(("close Nat", "A.«b #1».f", 82));
        assert_eq!(named("[close Nat] A.«b #1».f #82 (3) (4)"), is);
        assert_eq!(named(" [hand Nat] f #0"), Ok(("hand Nat", "f", 0)));
        for no in ["f #1", "[Nat] f", "[Nat] f #x", ""] {
            assert!(named(no).is_err(), "{no}");
        }
        let two = "\n= 3\tA.f\n> 7\tA.f #7 (1)\n: 7\tone\n< 7\ttwo\n* 7\tA.f #7 (1)\n\
                   = 9\tA.f\n> 7\tA.f #7 (1)\n: 7\tone\n< 7\ttwo\n< 7\t(another time as Lean's code) two\n\
                   = 10\tA.f\n> 7\tA.f #7 (1)\n: 7\tone\n\
                   = 11\tA.f\n! 11\tno value: X\n";
        let ran = each_question(two);
        let of = |i: usize| first_answers(&ran[i], &("A.f".to_string(), 7));
        let said =
            |a: &str, b: &str| Some(("A.f #7 (1)".to_string(), [a.to_string(), b.to_string()]));
        assert_eq!(ran.len(), 4);
        assert_eq!([of(0), of(1)], [said("one", "two"), said("one", "two")]);
        assert_eq!(of(2), said("one", "none: the process ended"));
        assert_eq!(of(3), None);
        let long = "x".repeat(300);
        let other = from_where_it_differs(&format!("{long}a"), &format!("{long}bc"));
        let like = format!("as answer 1 up to character 300: …{}bc", "x".repeat(50));
        assert_eq!(other, like);
        assert_eq!(from_where_it_differs("a", "ab"), "ab");
    }

    /// spec 040 FR126: a function on the list whose answers go by an address is excused where Lean's code gives several answers, and nowhere else.
    #[test]
    fn a_reason_by_an_address_excuses_no_other_call() {
        let list = "~ by the address of an object\nA.f\nA.g\n\n~ by the time that a call takes\nA.h\n\n~ another error, not in every run\nA.i\n";
        let known = parse_list_of("x", list, "4.36.0").unwrap();
        let of =
            |a: &str, b: &str| format!("A.f #1 (2)\n    Lean's code: {a}\n    the Rust:    {b}");
        let by_address = of(
            "3",
            "(Lean's code gives 9 answers in 44 tries, and never this) 4",
        );
        let wrong = BTreeMap::from([
            (
                "A.f".to_string(),
                vec![by_address.clone(), of("3", "3; it prints: x")],
            ),
            ("A.g".to_string(), vec![by_address, of("3", "4")]),
            ("A.h".to_string(), vec![of("3", "4")]),
            ("A.i".to_string(), vec![of("3", "4")]),
        ]);
        let (out, _) = not_listed(&known, &wrong, &BTreeMap::new());
        assert_eq!(out.len(), 1, "{out:?}");
        assert!(out[0].starts_with("A.g: 1 calls differ where"), "{out:?}");
        assert!(
            listed_in_vain(
                &known,
                &BTreeMap::new(),
                &["A.f", "A.i"].map(String::from).into()
            )
            .is_empty()
        );
    }

    /// spec 040 FR126 (positive controls): of two runs each answer of the function has to be one that Lean's code gave in one of them, whichever of the two runs says
    /// that this code gives several.
    #[test]
    fn an_answer_that_lean_never_gave_counts_in_either_run() {
        // (`[a] | [b]`: what Lean's code and the function say; `[a] * [b]`: the same, and that code says `[b]` itself another time)
        let run = |call: &str| {
            let said = |code: &str, its: &str, more: &str| {
                format!("> 0\tA.f #0 (1)\n: 0\t{code}\n< 0\t{its}\n{more}")
            };
            let l = match (call.split_once(" | "), call.split_once(" * ")) {
                (Some((code, its)), _) => said(code, its, ""),
                (_, Some((code, its))) => said(code, its, "* 0\tA.f #0 (1)\n"),
                _ => "+ 0\t\n".to_string(),
            };
            read(&format!("= 0\tA.f\n{l}+ 9\t\n"))
        };
        const NEVER: &str = "(Lean's code gives 2 answers in 44 tries, and never this) [c]";
        const SELDOM: &str = "(another time as Lean's code) [c]";
        let never = format!("[a, b] | {NEVER}");
        let seldom = format!("[a, b] | {SELDOM}");
        let (never, seldom) = (never.as_str(), seldom.as_str());
        for (first, second, differs) in [
            // the function says what Lean's code says the other time
            ("[a, b] | [b, a]", "[b, a] | [b, a]", false),
            ("[a, b] | [b, a]", "[a, b] * [b, a]", false),
            // garbage in the first run, and one of the two answers in the second
            (never, "[a, b] * [b, a]", true),
            (never, "[b, a] | [b, a]", true),
            (seldom, "[a, b] * [b, a]", true),
            // and the other way round
            ("[a, b] * [b, a]", never, true),
            ("[a, b] * [b, a]", seldom, true),
            ("the same", never, true),
            ("the same", "[a, b] * [b, a]", false),
            (never, never, true),
            // several answers in one run, and another of the function's in the other: one of them, or none
            ("[a, b] * [b, a]", "[b, a] | [a, b]", false),
            ("[a, b] * [b, a]", "[b, a] | [c]", true),
        ] {
            let (mut ran, second_run) = (run(first), run(second));
            take_second(&mut ran, &[], (second_run, &[]));
            let d = differences(&ran.code, &ran.side);
            assert_eq!(
                d.contains_key("A.f"),
                differs,
                "{first}, then {second}: {d:?}"
            );
            assert!(
                d.get("A.f")
                    .is_none_or(|t| t.len() == 1 && t[0].contains("[c]")),
                "{d:?}"
            );
        }
    }

    /// spec 040 FR126: a call that was right the first time and gets no answer in time the second one, asked with others of its function that differ, isn't held
    /// against it; one that differed the first time still is.
    #[test]
    fn what_the_second_run_has_no_time_for_is_as_the_first_one_says() {
        let later = parse_ends("0 3 itself late\n0 4 itself memory\n", &["A.f".to_string()]);
        let mut ran = read("= 0\tA.f\n+ 3\t\n> 4\tA.f #4 (1)\n: 4\t6\n< 4\t7\n");
        let mut second = read("= 0\tA.f\n> 3\tA.f #3 (1)\n: 3\t5\n> 4\tA.f #4 (1)\n: 4\t6\n");
        take_ends(&mut second, &later);
        let late = take_second(&mut ran, &[], (second, &later));
        assert_eq!(late, [3, 4].map(|c| ("A.f".to_string(), c)));
        let d = differences(&ran.code, &ran.side);
        assert!(
            d["A.f"].len() == 1 && d["A.f"][0].contains("slean: 7"),
            "{d:?}"
        );
    }

    /// spec 040 FR126 (positive controls): an end of the process in the function's own call counts whichever run it was in, and whatever the call's answers are
    /// besides, also where Lean's code itself gives several.
    #[test]
    fn an_end_counts_behind_an_answer_by_an_address() {
        let names = ["A.f"].map(String::from);
        let ended = parse_ends("0 4 itself ended a/b.rs:7:1:\n", &names);
        let first = "= 0\tA.f\n+ 0\t\n> 4\tA.f #4 (1)\n: 4\t[a, b]\n< 4\t[b, a]\n";
        for second in [
            "= 0\tA.f\n> 4\tA.f #4 (1)\n: 4\t[b, a]\n< 4\t[b, a]\n",
            "= 0\tA.f\n> 4\tA.f #4 (1)\n: 4\t[b, a]\n* 4\tA.f #4 (1)\n",
            "= 0\tA.f\n+ 0\t\n",
        ] {
            for (ends, later) in [(&ended[..], &[][..]), (&[][..], &ended[..])] {
                let mut ran = read(first);
                take_ends(&mut ran, ends);
                take_second(&mut ran, ends, (read(second), later));
                let d = differences(&ran.code, &ran.side);
                assert!(
                    d["A.f"].len() == 1 && d["A.f"][0].contains("a/b.rs:7:1"),
                    "{second}: {d:?}"
                );
            }
        }
    }

    /// spec 040 FR126: a call that had too little time or memory the first time is as the second run says: that's a slow machine, and no difference. Asked alone or
    /// among many, and where the second run is late, too, nobody knows.
    #[test]
    fn what_a_slow_machine_had_no_time_for_is_as_the_second_run_says() {
        for how in ["late", "memory"] {
            for (second, late, differs) in [
                ("> 3\tA.f #3 (4)\n: 3\t6\n< 3\t6\n", 0, false),
                ("", 1, false),
                ("> 3\tA.f #3 (4)\n: 3\t6\n< 3\t7\n", 0, true),
                ("> 3\tA.f #3 (4)\n: 3\t6\n", 1, true),
            ] {
                let first = "= 0\tA.f\n> 3\tA.f #3 (4)\n: 3\t6\n";
                let mut alone = read(first);
                if how == "late" {
                    alone.ended("A.f", 3, &Said::Silent);
                }
                let of_one = vec![End::of("A.f", &alone, (0, Some(3), how))];
                let mut many = read("= 0\tA.f\n+ 0\t\n");
                let of_many = parse_ends(&format!("0 3 itself {how}\n"), &["A.f".to_string()]);
                for (ran, ends) in [(&mut alone, of_one), (&mut many, of_many)] {
                    let second = read(&format!("= 0\tA.f\n{second}"));
                    let said = take_second(ran, &ends, (second, &[]));
                    let d = differences(&ran.code, &ran.side);
                    assert_eq!(
                        (said.len(), d.contains_key("A.f")),
                        (late, differs),
                        "{how}: {d:?}"
                    );
                }
            }
        }
    }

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
        let several = of(
            "3",
            "(Lean's code gives 2 answers in 44 tries, and never this) 3; it prints: 4",
        );
        assert!(prints_alone(&several));
        let another = |a: &str| of("3", &format!("{ANOTHER_TIME}{a}"));
        assert!(prints_alone(&another("3; it prints: PANIC at A.g")));
        assert!(!prints_alone(&another("4")));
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
        for f in PLANTED.into_iter().chain(SLOW_ONCE) {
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

    /// spec 040 FR126: a program's lines are of the function that it's at. (Two that wrote into one file gave functions each other's differences.)
    #[test]
    fn a_line_of_another_function_is_seen() {
        let r = read("= 0\tA.f\n> 0\tA.f #0 (1)\n: 0\t2\n");
        assert_eq!(another_s(&r, "> 1\tA.f #1 (2)"), None);
        assert_eq!(another_s(&r, ": 1\tA.g #1"), None);
        for other in ["A.g #1 (2)", "A.f.g #1 (2)", "A #1"] {
            let seen = another_s(&r, &format!("> 1\t{other}"));
            assert_eq!(seen, Some(("A.f".to_string(), other.to_string())));
        }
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
        let names = ["A.f", "A.g"].map(String::from);
        let ends = parse_ends(
            "0 3 code ended\n0 5 code ended c.rs:1:1:\n1 2 code ended\n1 9 code late\n",
            &names,
        );
        let alone = read(
            "= 0\tA.f\n> 5\tA.f #5 (1)\n: 5\t7\n< 5\t7\n= 1\tA.g\n> 9\tA.g #9 (1)\n: 9\t7\n< 9\t7\n",
        );
        let mut ran = Reader::default();
        assert!(not_leans_own(&ends, &alone.code, &mut ran).is_empty());
        let d = differences(&ran.code, &ran.side);
        assert_eq!(d.keys().collect::<Vec<_>>(), ["A.f"]);
        assert!(d["A.f"].len() == 1 && d["A.f"][0].contains("#5 (Lean's code by itself"));
        assert!(d["A.f"][0].contains("c.rs:1:1"));
    }

    /// spec 040 FR126 (positive controls): an end between two calls counts where Lean's code by itself comes past it, whichever of its calls it answers; where it
    /// doesn't, and where the program was late there, the run says the function's name, though other calls of it were compared.
    #[test]
    fn an_end_between_two_calls_is_said() {
        let out = "making the function or its arguments ended the process";
        // (what Lean's code by itself does: it answers other calls than the first; it begins one, and answers none; it's done without any; it ends there, too)
        for (alone, counts) in [
            ("> 1\tA.f #1 (1)\n: 1\t7\n< 1\t7\n".to_string(), true),
            ("> 2\tA.f #2 (1)\n".to_string(), true),
            (String::new(), true),
            (format!("! 0\t{out}\n"), false),
        ] {
            let ends = parse_ends("0 - - ended\n0 - - given up\n", &["A.f".to_string()]);
            let mut ran = read("= 0\tA.f\n+ 1\t\n+ 2\t\n");
            take_ends(&mut ran, &ends);
            let alone = read(&format!("= 0\tA.f\n{alone}"));
            let stopped = not_leans_own(&ends, &alone.code, &mut ran);
            let mut sum = Sum::default();
            let (unanswered, late) = (0, vec![]);
            let said = Ran {
                ran,
                unanswered,
                late,
                stopped,
            };
            sum.add(&["A.f".to_string()], "Nat", said);
            assert_eq!(
                (sum.wrong.len(), sum.stopped.len()),
                (counts as usize, !counts as usize)
            );
        }
        // (in a program of its own it's known behind which call: what that code answers before it says nothing)
        let first = read("= 0\tA.f\n> 3\tA.f #3 (1)\n: 3\t7\n< 3\t7\n");
        for (last, counts) in [
            ("> 3\tA.f #3 (1)\n: 3\t7\n< 3\t7\n", false),
            ("> 4\tA.f #4 (1)\n: 4\t7\n", true),
        ] {
            let ends = [End::of("A.f", &first, (0, None, "ended"))];
            assert_eq!(ends[0].behind, Some(3));
            let alone = read(&format!("= 0\tA.f\n{last}! 0\t{out}\n"));
            let mut ran = Reader::default();
            let stopped = not_leans_own(&ends, &alone.code, &mut ran);
            assert_eq!(
                (ran.side.calls.len(), stopped.len()),
                (counts as usize, !counts as usize)
            );
        }
        let late = parse_ends("0 - - late\n", &["A.f".to_string()]);
        assert_eq!(
            not_leans_own(&late, &Side::default(), &mut Reader::default()),
            ["A.f"]
        );
    }

    /// spec 040 FR126 (positive controls): a function that only a program of its own can ask counts as one among many does. An end is its own where Lean's code had
    /// answered the call; what it says otherwise, or not in time, is asked once more, and those calls alone.
    #[test]
    fn a_function_asked_alone_is_held_to_its_ends() {
        let mut ran = read(
            "= 0\tA.f\n> 0\tA.f #0 (1)\n: 0\t2\n< 0\t2\n> 1\tA.f #1 (2)\n: 1\t3\n< 1\t4\n\
             > 2\tA.f #2 (3)\n: 2\t5\n> 3\tA.f #3 (4)\n: 3\t6\n> 4\tA.f #4 (5)\n> 5\tA.f #5 (6)\n: 5\t7\n",
        );
        for (c, how) in [(2, Said::Ended), (3, Said::Silent), (4, Said::Silent)] {
            ran.ended("A.f", c, &how);
        }
        let cuts = [
            (0, Some(2), "ended"),
            (0, Some(3), "late"),
            (0, Some(4), "late"),
            (0, Some(5), "memory"),
            (0, None, "ended"),
        ];
        let ends: Vec<End> = cuts.map(|c| End::of("A.f", &ran, c)).into();
        let who: Vec<&str> = ends.iter().map(|e| &e.who[..]).collect();
        assert_eq!(who, ["itself", "itself", "code", "itself", "-"]);
        assert_eq!(in_doubt(&ran, &ends), [(0, 1), (0, 3), (0, 5)].into());
        // (the second time it says what Lean's code said the first time: that seldom happens, and counts)
        let second = read(
            "= 0\tA.f\n> 1\tA.f #1 (2)\n: 1\t3\n< 1\t3\n> 3\tA.f #3 (4)\n: 3\t6\n> 5\tA.f #5 (6)\n: 5\t7\n< 5\t7\n",
        );
        let late = take_second(&mut ran, &ends, (second, &[]));
        assert_eq!(late, [("A.f".to_string(), 3)]);
        let d = differences(&ran.code, &ran.side);
        let of = |c: usize| d["A.f"].iter().any(|t| t.contains(&format!("#{c} (")));
        assert_eq!([0, 1, 2, 3, 4].map(of), [false, true, true, true, false]);
        // (what broke something before the end between two calls is the function, where Lean's code by itself goes on)
        not_leans_own(
            &ends,
            &read("= 0\tA.f\n> 0\tA.f #0 (1)\n: 0\t2\n< 0\t2\n").code,
            &mut ran,
        );
        let d = differences(&ran.code, &ran.side);
        assert!(
            d["A.f"]
                .iter()
                .any(|t| t.contains("#6 (") && t.contains("broke something before")),
            "{d:?}"
        );
    }

    /// spec 040 FR126: a function whose code says something else each time isn't compared, whatever the function itself says: it has to be on the list by its
    /// name. One call that says the same twice makes it a comparison.
    #[test]
    fn what_lean_says_otherwise_each_time_is_no_comparison() {
        let names = ["A.f", "A.g"].map(String::from);
        let said = |text: &str| Ran {
            ran: read(text),
            unanswered: 0,
            late: vec![],
            stopped: vec![],
        };
        let mut sum = Sum::default();
        sum.add(
            &names,
            "Nat",
            said("= 0\tA.f\n* 0\tA.f #0 (1)\n* 1\tA.f #1 (2)\n= 1\tA.g\n* 0\tA.g #0 (1)\n+ 1\t\n"),
        );
        assert_eq!(sum.called, ["A.g".to_string()].into());
        assert_eq!(
            (sum.left_out["A.f"].as_str(), sum.answers["A.g"]),
            (EACH_TIME, 2)
        );
        assert!(
            !by_the_machine(EACH_TIME)
                && !by_the_machine(NO_TERM)
                && !by_the_machine(NO_ANSWER_BY_A_WAY)
        );
        // (a way by which Lean's code answers nothing is no slow machine)
        let silent = said("= 0\tA.f\n$ 0\t\n> 0\tA.f #0 (1)\n= 1\tA.g\n> 0\tA.g #0 (1)\n");
        let mut other = Sum::default();
        other.add(&names, "Nat", silent);
        assert_eq!(
            (
                other.left_out["A.f"].as_str(),
                other.left_out["A.g"].as_str()
            ),
            (NO_ANSWER_BY_A_WAY, NO_ANSWER)
        );
        let known = parse_list("x", "~ by the time that a call takes\nA.f\n").unwrap();
        assert!(not_listed(&known, &sum.wrong, &sum.left_out).0.is_empty());
        let known = parse_list("x", "= a\nA.h\n").unwrap();
        assert_eq!(not_listed(&known, &sum.wrong, &sum.left_out).0.len(), 1);
    }

    /// spec 040 FR126: a run says how many functions it doesn't compare by each cause, and their names.
    #[test]
    fn what_is_not_compared_is_counted_by_its_cause() {
        let list = parse_list(
            "of a test",
            "? no value: Std.Channel\nA.a\n? no value: function\nA.b\n? no instance: ForIn\nA.c\n? it makes a type\nA.d\nA.e\n",
        )
        .unwrap();
        let left: BTreeMap<String, String> = ["A.a", "A.b", "A.c", "A.d", "Z"]
            .map(|f| (f.to_string(), "why".into()))
            .into();
        let said = not_compared(&list, &left);
        let (counts, names) = said.split_once("\nby name:").unwrap();
        let counts: Vec<&str> = counts.lines().map(str::trim).collect();
        assert_eq!(
            counts,
            [
                "not compared, 4 in all:",
                "2  no value of an argument's type can be made (a promise, an open file, a server's state, …)",
                "1  it makes a type",
                "1  no instance",
            ]
        );
        assert!(names.contains("1  no value: Std.Channel: A.a") && !names.contains("Z"));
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
            stopped: vec![],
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
        // (what the other part's program says is of functions of its own)
        let mut part = Sum::default();
        part.add(
            &["B.f".to_string()],
            "Nat",
            said("= 0\tB.f\n! 0\tno value: B\n"),
        );
        sum.join(part);
        assert_eq!(
            (sum.left_out.len(), sum.called.len(), sum.unanswered),
            (2, 3, 3)
        );
    }

    /// spec 040 FR126: a function that differs, or isn't compared, has to be listed, and a listed one has to differ
    /// or be out of reach.
    #[test]
    fn the_list_is_what_a_run_finds() {
        let known = "= a\nA.f\nA.g\n~ by the time that a call takes\nA.h\n? c\nB.f\nB.g\n";
        let known = parse_list("x", known).unwrap();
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
