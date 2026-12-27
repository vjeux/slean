//! `cargo xtask lsp-diff`: the language server's answers against stock Lean's (spec 042 FR12).
//! Each file is opened in servers of the reference and in slean's, and all are asked the same
//! requests: the file's symbols, semantic tokens, folding ranges, inlay hints, interactive
//! diagnostics and workspace symbols, then, at identifier starts spread over the file, hovers,
//! definitions, declarations, type definitions, references, highlights, signature help, renames,
//! call hierarchy, goals and term goals (plain and interactive), widgets, code actions,
//! completions and the resolution of their first items. The answers are compared after
//! normalizing what differs between any two runs: the numbers of generated names (`_uniq.N`, `?u.N`,
//! `?m.N`, `_fvar.N`; whether two places of an answer have the same one is compared), RPC references and
//! session ids, a panic's backtrace, and each toolchain's own directory.
//!
//! Some answers depend on timing in the reference too (the order diagnostics are reported in is
//! the order tasks end in). So the reference is compared with itself on every use: an answer on
//! which its servers disagree is neither a difference of slean's nor an agreement, and a
//! difference is reported only when slean's answer is one that none of `--references` servers of
//! the reference gave while they all gave another.

use crate::lsp_replay::{Lsp, hover_positions};
use crate::mutant_fuzz::Names;
use crate::util::{Args, jobs, par_map, repo_root};
use serde_json::{Value, json};
use slean_oracle::asked::Cases;
use std::collections::BTreeMap;
use std::hash::{Hash as _, Hasher as _};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  lsp-diff [--slean BIN] [--reference BIN] [--positions N] [--references N] [--settle SECS]
           [--timeout SECS] [--jobs J] [--show N] [--sample N] [--seed S] <file or dir>...
      The language server's answers against stock Lean's (spec 042 FR12): each file (or each
      `.lean` file of a directory) opened in two servers of the reference and in slean's, all
      asked the same requests (document symbols, semantic tokens, folding ranges, inlay hints,
      interactive diagnostics, workspace symbols; and at --positions identifier starts, 10 by
      default: hover, definition, declaration, type definition, references, highlights, signature
      help, rename, call hierarchy, plain and interactive goals, widgets, code actions, completion
      and the resolution of its first items), the answers compared once generated names, RPC
      references, backtraces and toolchain directories are normalized. An answer of slean's that
      neither reference gave is asked of --references (12) servers of it in all; those they
      disagree on are counted apart, as neither a difference nor an agreement. A server is asked
      once its workspace symbols have not changed for --settle (2) seconds: its watchdog loads
      the toolchain's references in the background. A directory that is a checkout of Lean's
      sources stands for its tests/elab and tests/server_interactive; --sample N asks N of the
      files only, those that seed S (1) picks. Asks every file; prints the requests per method and
      the first --show (20) differences; fails, naming each, if any answer differs from the one all
      references gave, if a file could not be asked, or if fewer than nine in ten were answered in
      time. BIN defaults to target/slean-toolchain/bin/lean, the reference to stock Lean's.
";

/// One request to every server that has a file open.
struct Question {
    method: String,
    /// The position ("line:column") or query, for the report.
    at: String,
    params: Value,
}

/// One server's answers to a question, each with its method: the question's own, then those of the
/// requests its answer led to (the first items of a completion list, resolved).
type Answers = Vec<(String, String)>;

/// What the answers to one request say.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    /// Every reference gave slean's answer.
    Same,
    /// Neither the references nor slean answered in time.
    Unanswered,
    /// The references gave several answers, slean's among them.
    Among,
    /// The references gave several answers, none of them slean's.
    Beside,
    /// Slean's answer has the messages of a reference's in another order ([`IN_ANY_ORDER`]).
    Order,
    /// Slean's answer differs in what is [`KNOWN`] of the file, and in nothing else.
    Known,
    /// The references all gave one answer, and slean another.
    Different,
}

/// How many [`Verdict`]s there are.
const VERDICTS: usize = 7;

/// The request whose answer is a list in the order in which the tasks ended that each message is of: a linter's, and what the next command says
/// meanwhile. (Stock Lean's servers differ from one another in that, one time in a hundred: more seldom than twelve of them show.)
const IN_ANY_ORDER: &str = "Lean.Widget.getInteractiveDiagnostics";

/// Whether so many of a run's `asked` lists of messages in another order than stock Lean's are chance: two, or one in a hundred. An order that's
/// always another one isn't.
fn order_is_chance(others: usize, asked: usize) -> bool {
    others <= 2.max(asked / 100)
}

/// Whether the answers `a` and `b` are lists of the same messages.
fn same_messages(a: &str, b: &str) -> bool {
    let messages = |s: &str| {
        let all: Vec<Value> = serde_json::from_str(s).ok()?;
        let mut all: Vec<String> = all.iter().map(Value::to_string).collect();
        all.sort();
        Some(all)
    };
    messages(a).is_some_and(|a| Some(a) == messages(b))
}

/// How a file's answers may differ from stock Lean's.
enum Known {
    /// These messages alone, each by its line and its whole text, stock Lean's and slean's.
    Texts(&'static [(u64, &'static str, &'static str)]),
    /// Stock Lean has no message, and slean these, each by its line, its severity and its whole text.
    Only(&'static [(u64, u64, &'static str)]),
    /// Stock Lean offers no change of the text, and slean this one alone, by its title, at these places.
    Offer(&'static str, &'static [&'static str]),
    /// The file's outline has these entries more, each by its name and the lines on which it begins and ends, and all of stock Lean's.
    Entries(&'static [(&'static str, u64, u64)]),
    /// The type of a `match` in compiled code, which is shown as `cases x : lcErased` by stock Lean, is not nothing here: `lcAny`, or `tobj` once
    /// types are those of what runs. All else is the same.
    TypeOfCases,
}

/// What slean answers otherwise and is known, by the test's file: exactly this of its messages. Nothing else in that file is excused, and none
/// of it in another.
const KNOWN: &[(&str, Known)] = &[
    // Difference-Approved: coordinator, Dec 26 2026. DIFFERENCES.md, "Terms share their equal parts": how many objects a reduced term has.
    (
        "KyleAlg.lean",
        Known::Texts(&[
            (265, "43", "37"),
            (267, "51", "47"),
            (269, "57", "51"),
            (271, "63", "55"),
            (273, "69", "59"),
            (275, "75", "63"),
            (
                280,
                "@OfNat.ofNat.{0} Nat (nat_lit 81) (instOfNatNat (nat_lit 81))",
                "@OfNat.ofNat.{0} Nat (nat_lit 67) (instOfNatNat (nat_lit 67))",
            ),
        ]),
    ),
    // Difference-Approved: coordinator, Dec 26 2026. `data/differences.txt`, "Heartbeats": with 100 heartbeats stock Lean's `simp` comes to that limit,
    // as the test expects, and here it comes to the recursion's first; `#guard_msgs` says so and offers to write it down.
    (
        "3554.lean",
        Known::Only(&[
            (
                16,
                1,
                "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information",
            ),
            (
                13,
                1,
                "❌️ Docstring on `#guard_msgs` does not match generated message:\n\n- error: (deterministic) timeout, maximum number of heartbeats (100) has been reached\n-\n- Note: Use `set_option maxHeartbeats <num>` to set the limit.\n-\n- Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.\n+ error: maximum recursion depth has been reached\n+ use `set_option maxRecDepth <num>` to increase limit\n+ use `set_option diagnostics true` to get diagnostic information\n",
            ),
        ]),
    ),
    (
        "3554.lean",
        Known::Offer(
            "Update #guard_msgs with generated message",
            &["7:0", "9:6", "11:28", "13:1", "16:13"],
        ),
    ),
    // Difference-Approved: coordinator, Dec 25 2026. DIFFERENCES.md, "Code that Lean's compiler gets wrong", "A type in one branch": the test shows
    // the code of a `match` that gives a type in one alternative.
    ("lcnf2.lean", Known::TypeOfCases),
    // Difference-Approved: coordinator, Dec 26 2026. `data/deferred-heartbeat.txt`: `try?` with 500 heartbeats finds the proof here, and stock
    // Lean's comes to its limit before it does.
    (
        "try_heartbeats.lean",
        Known::Only(&[
            (78, 3, "Try this:\n  [apply] exact customGoalHolds"),
            (
                75,
                1,
                "❌️ Docstring on `#guard_msgs` does not match generated message:\n\n- info: Try these:\n-   [apply] expensive_meta_tactic\n-   [apply] exact customGoalHolds✝\n+ info: Try this:\n+   [apply] exact customGoalHolds\n",
            ),
        ]),
    ),
    // Difference-Approved: coordinator, Dec 26 2026. `def have` and `def if`: the name is missing, for it's a keyword. Lean's outline leaves such a
    // definition out, and here it has an entry `def` (as in 1.22.0). The entry goes with the repair.
    (
        "incrementalCombinator.lean",
        Known::Entries(&[("def", 39, 46), ("def", 68, 75)]),
    ),
];

/// The request that asks for what can be changed at a place.
const OFFERS: &str = "textDocument/codeAction";

/// The request that asks for a file's outline.
const OUTLINE: &str = "textDocument/documentSymbol";

/// Whether the answers `reference` and `slean` to `method` at `at` of `file` differ in nothing but in what is [`KNOWN`] of it.
fn is_known(file: &str, method: &str, at: &str, reference: &str, slean: &str) -> bool {
    KNOWN.iter().any(|(f, known)| {
        *f == file
            && match known {
                Known::Offer(title, places) => {
                    method == OFFERS
                        && places.contains(&at)
                        && reference == "[]"
                        && is_offer(slean, title)
                }
                Known::Entries(more) => method == OUTLINE && has_entries(reference, slean, more),
                _ => known.is_all(method, reference, slean),
            }
    })
}

/// Whether slean's outline is `reference` and the entries `more`, each once, at whatever place in the list.
fn has_entries(reference: &str, slean: &str, more: &[(&str, u64, u64)]) -> bool {
    let entries = |s: &str| serde_json::from_str::<Vec<Value>>(s).ok();
    let (Some(a), Some(b)) = (entries(reference), entries(slean)) else {
        return false;
    };
    let is = |e: &Value, (name, first, last): &(&str, u64, u64)| {
        let line = |end: &str| e["range"][end]["line"].as_u64().map(|l| l + 1);
        e["name"] == *name && (line("start"), line("end")) == (Some(*first), Some(*last))
    };
    let (known, rest): (Vec<Value>, Vec<Value>) =
        b.into_iter().partition(|e| more.iter().any(|m| is(e, m)));
    rest == a && known.len() == more.len() && more.iter().all(|m| known.iter().any(|e| is(e, m)))
}

/// Whether `answer` is one change of the text and no other, the one that a command's own message offers under this title.
fn is_offer(answer: &str, title: &str) -> bool {
    let all = serde_json::from_str::<Vec<Value>>(answer).unwrap_or_default();
    let [one] = &all[..] else {
        return false;
    };
    one["title"] == title
        && one["kind"] == "quickfix"
        && one["data"]["providerName"] == "Lean.CodeAction.cmdCodeActionProvider"
}

impl Known {
    fn is_all(&self, method: &str, reference: &str, slean: &str) -> bool {
        let messages = |s: &str| serde_json::from_str::<Vec<Value>>(s).ok();
        let (Some(a), Some(b)) = (messages(reference), messages(slean)) else {
            return false;
        };
        let line = |m: &Value| m["range"]["start"]["line"].as_u64().map(|l| l + 1);
        let same_but_for_the_text = |a: &Value, b: &Value| {
            let without = |m: &Value| {
                let mut m = m.clone();
                m["message"] = Value::Null;
                m
            };
            without(a) == without(b)
        };
        method == IN_ANY_ORDER
            && a != b
            && match self {
                Known::Texts(texts) => {
                    let known = |a: &Value, b: &Value| {
                        texts.iter().any(|(at, r, s)| {
                            line(a) == Some(*at)
                                && (text(a), text(b)) == (r.to_string(), s.to_string())
                        }) && same_but_for_the_text(a, b)
                    };
                    a.len() == b.len() && a.iter().zip(&b).all(|(a, b)| a == b || known(a, b))
                }
                Known::Only(texts) => {
                    let is = |m: &Value, (at, severity, says): &(u64, u64, &str)| {
                        line(m) == Some(*at) && m["severity"] == *severity && text(m) == *says
                    };
                    a.is_empty()
                        && b.len() == texts.len()
                        && texts.iter().all(|t| b.iter().any(|m| is(m, t)))
                }
                Known::TypeOfCases => {
                    let (a, b) = (Value::Array(a), Value::Array(b));
                    same_but_for_the_type_of_cases(&a, &b, &mut String::new())
                }
                // ([`is_known`] asks it: an offer is no message, nor is an outline's entry)
                Known::Offer(..) | Known::Entries(..) => false,
            }
    }
}

/// Whether slean's messages `b` are stock Lean's `a`, but for [`Known::TypeOfCases`]; `before` is the text that stands before them.
fn same_but_for_the_type_of_cases(a: &Value, b: &Value, before: &mut String) -> bool {
    match (a, b) {
        (Value::Object(a), Value::Object(b)) => {
            let same = |((k, a), (l, b))| k == l && same_but_for_the_type_of_cases(a, b, before);
            a.len() == b.len() && a.iter().zip(b).all(same)
        }
        (Value::Array(a), Value::Array(b)) => {
            let same = |(a, b)| same_but_for_the_type_of_cases(a, b, before);
            a.len() == b.len() && a.iter().zip(b).all(same)
        }
        (Value::String(a), Value::String(b)) => {
            let line = before.rsplit('\n').next().unwrap_or_default();
            let of_cases = line.trim_start().starts_with("cases ") && line.ends_with(" : ");
            let known = of_cases && a == "lcErased" && matches!(&b[..], "lcAny" | "tobj");
            before.clone_from(a);
            a == b || known
        }
        _ => a == b,
    }
}

/// What a message says: the texts in it, one after the other.
fn text(message: &Value) -> String {
    fn walk(v: &Value, out: &mut String) {
        match v {
            Value::Object(m) => m.iter().for_each(|(k, v)| match (k.as_str(), v) {
                ("text", Value::String(s)) => out.push_str(s),
                _ => walk(v, out),
            }),
            Value::Array(all) => all.iter().for_each(|v| walk(v, out)),
            _ => {}
        }
    }
    let mut out = String::new();
    walk(&message["message"], &mut out);
    out
}

fn verdict(references: &[&str], slean: &str) -> Verdict {
    let varies = references.windows(2).any(|w| w[0] != w[1]);
    match (varies, references.contains(&slean)) {
        (false, true) if slean == unanswered() => Verdict::Unanswered,
        (false, true) => Verdict::Same,
        (true, true) => Verdict::Among,
        (true, false) => Verdict::Beside,
        (false, false) => Verdict::Different,
    }
}

/// What stands for an answer that didn't come in time ([`ask`]), normalized.
fn unanswered() -> String {
    json!(Lsp::TIMED_OUT).to_string()
}

/// One request's answers that slean's is not one of.
struct Unmatched {
    verdict: Verdict,
    file: String,
    method: String,
    at: String,
    reference: String,
    slean: String,
    references: usize,
}

impl Unmatched {
    /// What it's called in each run that asks its file (spec 004 FR93).
    fn name(&self) -> String {
        format!("{} {} {}", self.file, self.method, self.at)
            .trim()
            .to_string()
    }
}

/// A file's requests by method, counted by verdict, and those slean's answer matched no
/// reference's, or that nobody answered.
type FileResult = (BTreeMap<String, [usize; VERDICTS]>, Vec<Unmatched>);

struct Options {
    reference: PathBuf,
    slean: PathBuf,
    positions: usize,
    references: usize,
    settle: Duration,
    timeout: Duration,
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let valued = [
        "slean",
        "reference",
        "positions",
        "references",
        "settle",
        "timeout",
        "jobs",
        "show",
        "sample",
        "seed",
    ];
    let args = Args::parse(args, &valued)?;
    args.check(&valued)?;
    let num = |name: &str, default: u64| -> Result<u64, String> {
        args.value(name)
            .map(|v| v.parse::<u64>().map_err(|_| format!("--{name}: {v}")))
            .unwrap_or(Ok(default))
    };
    let canonical =
        |p: PathBuf| std::fs::canonicalize(&p).map_err(|e| format!("{}: {e}", p.display()));
    let slean = canonical(
        args.value("slean")
            .map(PathBuf::from)
            .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lean")),
    )?;
    let reference = crate::util::stock_program(args.value("reference"), "lean")?;
    let options = Options {
        reference,
        slean,
        positions: num("positions", 10)? as usize,
        references: num("references", 12)?.max(2) as usize,
        settle: Duration::from_secs(num("settle", 2)?),
        timeout: Duration::from_secs(num("timeout", 120)?),
    };
    let show = num("show", 20)? as usize;
    let mut files: Vec<PathBuf> = Vec::new();
    for p in &args.positional {
        let path = canonical(PathBuf::from(p))?;
        if !path.is_dir() {
            files.push(path);
            continue;
        }
        let tests = ["tests/elab", "tests/server_interactive"].map(|t| path.join(t));
        let dirs = match tests.iter().all(|t| t.is_dir()) {
            true => tests.to_vec(),
            false => vec![path],
        };
        for dir in dirs {
            let mut v: Vec<PathBuf> = std::fs::read_dir(&dir)
                .map_err(|e| format!("{}: {e}", dir.display()))?
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().is_some_and(|x| x == "lean"))
                .collect();
            v.sort();
            files.extend(v);
        }
    }
    if args.has("sample") {
        files = sample(files, num("sample", 0)? as usize, num("seed", 1)?);
    }
    if files.is_empty() {
        return Err(format!("no files\n{USAGE}"));
    }
    let results = par_map(
        &files,
        jobs(&args, 6 * slean_oracle::room::GIB).min(8),
        |file| diff_file(file, &options),
    );
    let mut methods: BTreeMap<String, [usize; VERDICTS]> = BTreeMap::new();
    let mut unmatched = Vec::new();
    let (mut unasked, mut endless) = (Vec::new(), 0);
    let mut said = asked(&files, options.positions)?;
    for (file, r) in files.iter().zip(results) {
        let (m, u) = match r {
            Ok(Some(r)) => r,
            Ok(None) => {
                endless += 1;
                let why = "neither the reference nor slean comes to its end";
                said.left_out.insert(name_of(file), why.into());
                continue;
            }
            Err(e) => {
                println!("NOT ASKED: {}: {e}", file.display());
                unasked.push(name_of(file));
                continue;
            }
        };
        for (k, n) in m {
            let e = methods.entry(k).or_default();
            (0..VERDICTS).for_each(|i| e[i] += n[i]);
        }
        unmatched.extend(u);
    }
    println!(
        "| method | same | no answer in time | reference varies, slean's among its answers | \
         reference varies, slean's not among them | the same messages in another order | known | different |\n|---|---|---|---|---|---|---|---|"
    );
    let mut total = [0usize; VERDICTS];
    for (k, n) in &methods {
        println!("| {k} | {} |", n.map(|n| n.to_string()).join(" | "));
        (0..VERDICTS).for_each(|i| total[i] += n[i]);
    }
    for u in &unmatched {
        let why = match u.verdict {
            Verdict::Unanswered => "nobody answered in time",
            Verdict::Beside => "the reference says something else each time",
            _ => continue,
        };
        said.left_out.insert(u.name(), why.into());
    }
    unmatched.retain(|u| u.verdict != Verdict::Unanswered);
    unmatched.sort_by_key(|u| std::cmp::Reverse(u.verdict));
    for u in unmatched.iter().take(show) {
        let (r, s) = excerpts(&u.reference, &u.slean);
        let what = match u.verdict {
            Verdict::Different => "DIFFERENT",
            Verdict::Known => "KNOWN (`KNOWN` in lsp_diff.rs)",
            _ => "UNDECIDED (the reference varies)",
        };
        println!(
            "{what}: {} {} at {}, {} references\n  reference: {r}\n  slean:     {s}",
            u.file, u.method, u.at, u.references
        );
    }
    let [same, late, among, beside, order, known, different] = total;
    let lists = methods.get(IN_ANY_ORDER).map_or(0, |n| n.iter().sum());
    let differ = unmatched.iter().filter(|u| u.verdict == Verdict::Different);
    said.wrong.extend(differ.clone().map(Unmatched::name));
    said.wrong.extend(unasked.iter().cloned());
    println!("{}", said.line());
    println!(
        "lsp-diff: {} files, {} requests: {same} the same, {different} different; the reference \
         disagrees with itself on {}, slean's answer among its answers on {among} of them; {order} \
         with the same messages in another order; \
         {late} not answered in time; {known} with a known difference; {endless} files that neither comes to the end of",
        files.len(),
        total.iter().sum::<usize>(),
        among + beside
    );
    if different == 0 && unasked.is_empty() {
        if !order_is_chance(order, lists) {
            return Err(format!(
                "lsp-diff: {order} of {lists} files have their messages in another order than stock Lean's: more than chance"
            ));
        }
        crate::mutant_fuzz::enough(files.len() - endless, files.len(), "files")
            .map_err(|e| format!("lsp-diff: {e}"))?;
        let (told, all) = (same + among + beside + order + known, total.iter().sum());
        return crate::mutant_fuzz::enough(told, all, "answers")
            .map_err(|e| format!("lsp-diff: {e}"));
    }
    let differ = differ.map(Unmatched::name);
    let differ = differ.chain(unasked.iter().map(|f| format!("{f} (not asked)")));
    Err(format!(
        "lsp-diff: {different} answer(s) differ from the reference's, {} file(s) not asked: {}",
        unasked.len(),
        differ.collect::<Vec<_>>().join(", ")
    ))
}

/// What the servers are asked about `files`.
fn asked(files: &[PathBuf], positions: usize) -> Result<Cases, String> {
    let mut key = slean_oracle::hash::KeyBuilder::new("lsp-diff");
    for file in files {
        let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        let text = slean_oracle::differences::without_what_it_shows(&name_of(file), &text);
        key.str(&name_of(file)).str(&text);
        for q in questions(Path::new(&name_of(file)), &text, positions) {
            key.str(&q.method).str(&q.at);
        }
    }
    Ok(Cases::new(key.finish()))
}

/// `n` of `files`, those that `seed` picks, in their order.
fn sample(files: Vec<PathBuf>, n: usize, seed: u64) -> Vec<PathBuf> {
    // (a file's place in the seed's order: the hash of its name and the seed)
    let key = |f: &PathBuf| {
        let mut h = std::hash::DefaultHasher::new();
        (seed, name_of(f)).hash(&mut h);
        h.finish()
    };
    let mut order: Vec<&PathBuf> = files.iter().collect();
    order.sort_by_cached_key(|f| key(f));
    let picked: std::collections::BTreeSet<PathBuf> = order.into_iter().take(n).cloned().collect();
    files.into_iter().filter(|f| picked.contains(f)).collect()
}

/// `file`'s name in a report.
fn name_of(file: &Path) -> String {
    let name = file.file_name().unwrap_or_default();
    name.to_string_lossy().into_owned()
}

/// The toolchain directory of a `bin/lean`.
fn toolchain_dir(bin: &Path) -> String {
    bin.parent()
        .and_then(Path::parent)
        .map(|d| d.display().to_string())
        .unwrap_or_default()
}

/// The two answers from a little before their first difference, at most 300 characters each.
fn excerpts(a: &str, b: &str) -> (String, String) {
    let (ca, cb): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let first = ca.iter().zip(&cb).take_while(|(x, y)| x == y).count();
    let from = first.saturating_sub(80);
    let cut = |c: &[char]| -> String {
        let s: String = c.iter().skip(from).take(300).collect();
        format!("{}{s}", if from > 0 { "…" } else { "" })
    };
    (cut(&ca), cut(&cb))
}

/// The answers `[a, b, slean]` of two servers of the reference and of slean's, or nothing where none of the three came to the end of `file` in
/// time: a test of Lean's that waits for another version of itself, which nobody sends here. One that some of them alone don't finish is an error.
fn all_or_none<T>(
    file: &Path,
    [a, b, slean]: [Result<T, String>; 3],
) -> Result<Option<[T; 3]>, String> {
    let late = |r: &Result<T, String>| matches!(r, Err(e) if e == Lsp::TIMED_OUT);
    if late(&a) && late(&b) && late(&slean) {
        println!(
            "not compared: {}: neither the reference nor slean comes to its end",
            file.display()
        );
        return Ok(None);
    }
    Ok(Some([a?, b?, slean?]))
}

/// Asks two servers of the reference and slean's the requests on `file`, then more servers of the
/// reference those whose answer from slean neither gave. Nothing for a file that neither the reference nor slean comes to the end of in time.
fn diff_file(file: &Path, o: &Options) -> Result<Option<FileResult>, String> {
    let text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
    let text = slean_oracle::differences::without_what_it_shows(&name_of(file), &text);
    let questions = questions(file, &text, o.positions);
    let all: Vec<&Question> = questions.iter().collect();
    let [a, b, slean] = std::thread::scope(|s| {
        [&o.reference, &o.reference, &o.slean]
            .map(|bin| s.spawn(|| interview(bin, file, &text, &all, o)))
            .map(|h| h.join().map_err(|_| "a server's thread panicked")?)
    });
    let Some([a, b, slean]) = all_or_none(file, [a, b, slean])? else {
        return Ok(None);
    };
    let mut references = vec![a, b];
    // (question, answer) of each answer of slean's no reference gave yet
    let missing = |references: &[Vec<Answers>]| -> Vec<usize> {
        let open = |q: &usize| {
            let q = *q;
            (0..slean[q].len()).any(|k| {
                !references
                    .iter()
                    .any(|r| r[q].get(k).is_some_and(|x| *x == slean[q][k]))
            })
        };
        (0..questions.len()).filter(open).collect()
    };
    while references.len() < o.references {
        let open = missing(&references);
        if open.is_empty() {
            break;
        }
        let asked: Vec<&Question> = open.iter().map(|&q| &questions[q]).collect();
        let answers = interview(&o.reference, file, &text, &asked, o)?;
        // The questions not asked again keep the first server's answers.
        let mut r = references[0].clone();
        for (q, x) in open.into_iter().zip(answers) {
            r[q] = x;
        }
        references.push(r);
    }
    let mut methods: BTreeMap<String, [usize; VERDICTS]> = BTreeMap::new();
    let mut unmatched = Vec::new();
    for (q, question) in questions.iter().enumerate() {
        for (k, (method, s)) in slean[q].iter().enumerate() {
            let given: Vec<&str> = references
                .iter()
                .map(|r| r[q].get(k).map_or("no such item", |x| x.1.as_str()))
                .collect();
            let v = match verdict(&given, s) {
                Verdict::Different
                    if is_known(&name_of(file), method, &question.at, given[0], s) =>
                {
                    Verdict::Known
                }
                Verdict::Different if method == IN_ANY_ORDER => {
                    match given.iter().any(|r| same_messages(r, s)) {
                        true => Verdict::Order,
                        false => Verdict::Different,
                    }
                }
                v => v,
            };
            methods.entry(method.clone()).or_default()[v as usize] += 1;
            if !matches!(v, Verdict::Same | Verdict::Among | Verdict::Order) {
                unmatched.push(Unmatched {
                    verdict: v,
                    file: name_of(file),
                    method: method.clone(),
                    at: question.at.clone(),
                    reference: given[0].to_string(),
                    slean: s.clone(),
                    references: given.len(),
                });
            }
        }
    }
    Ok(Some((methods, unmatched)))
}

/// What is asked of a server that has `file` (its text `text`) open.
fn questions(file: &Path, text: &str, positions: usize) -> Vec<Question> {
    let doc = json!({"uri": format!("file://{}", file.display())});
    let lines = text.lines().count();
    let mut out = Vec::new();
    let mut add = |method: &str, at: &str, params: Value| {
        out.push(Question {
            method: method.into(),
            at: at.into(),
            params,
        })
    };
    for m in [
        "textDocument/documentSymbol",
        "textDocument/semanticTokens/full",
        "textDocument/foldingRange",
    ] {
        add(m, "", json!({"textDocument": doc}));
    }
    let whole =
        json!({"start": {"line": 0, "character": 0}, "end": {"line": lines, "character": 0}});
    add(
        "textDocument/inlayHint",
        "",
        json!({"textDocument": doc, "range": whole}),
    );
    add(
        "Lean.Widget.getInteractiveDiagnostics",
        "",
        json!({"lineRange?": {"start": 0, "end": lines}}),
    );
    for q in ["Nat", "add", "List.map", "x", "foo", "eq"] {
        add("workspace/symbol", q, json!({"query": q}));
    }
    let mut at = hover_positions(text);
    if at.len() > positions {
        let n = at.len();
        at = (0..positions).map(|k| at[k * n / positions]).collect();
    }
    for (line, character) in at {
        let pos = json!({"line": line, "character": character});
        let tdp = json!({"textDocument": doc, "position": pos});
        let here = format!("{}:{}", line + 1, character);
        for m in [
            "textDocument/hover",
            "textDocument/definition",
            "textDocument/declaration",
            "textDocument/typeDefinition",
            "textDocument/documentHighlight",
            "textDocument/signatureHelp",
            "textDocument/prepareRename",
            "textDocument/prepareCallHierarchy",
            "$/lean/plainGoal",
            "$/lean/plainTermGoal",
            "Lean.Widget.getInteractiveGoals",
            "Lean.Widget.getInteractiveTermGoal",
            "Lean.Widget.getWidgets",
            "textDocument/completion",
        ] {
            add(m, &here, tdp.clone());
        }
        let mut refs = tdp.clone();
        refs["context"] = json!({"includeDeclaration": true});
        add("textDocument/references", &here, refs);
        let mut rename = tdp.clone();
        rename["newName"] = json!("lspDiffRenamed");
        add("textDocument/rename", &here, rename);
        let mut action = json!({"textDocument": doc, "range": {"start": pos, "end": pos}});
        action["context"] = json!({"diagnostics": []});
        add("textDocument/codeAction", &here, action);
    }
    out
}

/// Opens `file` in a new server of `bin` and asks it `questions`, once it has processed the file and
/// loaded its toolchain's references: its answers, in order, normalized.
fn interview(
    bin: &Path,
    file: &Path,
    text: &str,
    questions: &[&Question],
    o: &Options,
) -> Result<Vec<Answers>, String> {
    let dir = file.parent().ok_or("a file without a directory")?;
    let uri = format!("file://{}", file.display());
    let sysroot = toolchain_dir(bin);
    let env = [("LEAN_BACKTRACE".to_string(), "0".to_string())];
    let mut lsp = Lsp::start(bin, &[], dir, &env, None)?;
    lsp.initialize(dir, o.timeout)?;
    lsp.notify(
        "textDocument/didOpen",
        json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}),
    )?;
    lsp.processed(&uri, 1, Instant::now(), o.timeout)?;
    let (mut symbols, mut since) = (Value::Null, Instant::now());
    let deadline = Instant::now() + o.timeout;
    while since.elapsed() < o.settle && Instant::now() < deadline {
        let now = ask(
            &mut lsp,
            "workspace/symbol",
            json!({"query": "add"}),
            o.timeout,
        )?;
        if now != symbols {
            (symbols, since) = (now, Instant::now());
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    let session = ask(
        &mut lsp,
        "$/lean/rpc/connect",
        json!({"uri": uri}),
        o.timeout,
    )?;
    let session = session["sessionId"].clone();
    let mut out = Vec::new();
    for q in questions {
        let answer = if q.method.starts_with("Lean.Widget.") {
            // A session no client keeps alive for 30 s is dropped.
            let alive = json!({"uri": uri, "sessionId": session});
            lsp.notify("$/lean/rpc/keepAlive", alive)?;
            let start = json!({"line": 0, "character": 0});
            let pos = q.params.get("position").unwrap_or(&start);
            let call = json!({"textDocument": {"uri": uri}, "position": pos, "sessionId": session, "method": q.method, "params": q.params});
            ask(&mut lsp, "$/lean/rpc/call", call, o.timeout)?
        } else {
            ask(&mut lsp, &q.method, q.params.clone(), o.timeout)?
        };
        let mut answers = vec![(q.method.clone(), normalize(&answer, &sysroot))];
        if q.method == "textDocument/completion" {
            let items = answer["items"].as_array().cloned().unwrap_or_default();
            for item in items.into_iter().take(3) {
                let method = "completionItem/resolve";
                let r = ask(&mut lsp, method, item, o.timeout)?;
                answers.push((method.to_string(), normalize(&r, &sysroot)));
            }
        }
        out.push(answers);
    }
    lsp.stop();
    Ok(out)
}

/// `method`'s answer (its result, else its error; `"timed out"` when none comes in time).
fn ask(lsp: &mut Lsp, method: &str, params: Value, timeout: Duration) -> Result<Value, String> {
    let id = lsp.request(method, params)?;
    let deadline = Instant::now() + timeout;
    loop {
        let v = match lsp.next(deadline) {
            Ok(v) => v,
            Err(e) if e == Lsp::TIMED_OUT => return Ok(json!(e)),
            Err(e) => return Err(e),
        };
        if v.get("id") == Some(&json!(id)) && v.get("method").is_none() {
            return Ok(v
                .get("result")
                .or(v.get("error"))
                .cloned()
                .unwrap_or(Value::Null));
        }
    }
}

/// `v` as canonical JSON text (object keys sorted), with what differs between any two runs
/// normalized: the numbers of generated names by their first use in an answer, in each item of one that's a list ([`Names`]), RPC
/// references (`"p"`) and session ids, a panic's backtrace, the toolchain's directory.
fn normalize(v: &Value, sysroot: &str) -> String {
    fn walk(v: &Value, sysroot: &str, names: &mut Names) -> Value {
        let here = |s: &str| s.replace(&format!("{sysroot}/"), "SYSROOT/");
        match v {
            Value::Object(m) => {
                let mut out = serde_json::Map::new();
                let mut keys: Vec<&String> = m.keys().collect();
                keys.sort();
                for k in keys {
                    // Keys too: a rename's changes are keyed by the files' URIs.
                    let key = names.renumber(&here(k));
                    let x = match (k.as_str(), &m[k]) {
                        ("p", Value::String(_)) => json!("P"),
                        ("sessionId", _) => json!("S"),
                        (_, x) => walk(x, sysroot, names),
                    };
                    out.insert(key, x);
                }
                Value::Object(out)
            }
            Value::Array(a) => Value::Array(a.iter().map(|x| walk(x, sysroot, names)).collect()),
            Value::String(s) => {
                let s = slean_oracle::normalize::without_backtraces(s);
                Value::String(names.renumber(&here(&s)))
            }
            _ => v.clone(),
        }
    }
    let one = |v: &Value| walk(v, sysroot, &mut Names::default());
    // (each message of a list of them has names of its own)
    match v {
        Value::Array(a) => Value::Array(a.iter().map(one).collect()),
        _ => one(v),
    }
    .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 042 FR12: what is known is exactly those messages of that file. Anything else is a difference: other numbers, another line, a message
    /// more or fewer, another file, another request.
    #[test]
    fn a_known_difference_excuses_itself_alone() {
        let message = |line: u64, severity: u64, says: &str| json!({"message": {"append": [{"text": says}, {"text": ""}]}, "severity": severity, "range": {"start": {"line": line - 1, "character": 0}}});
        let list = |all: &[Value]| Value::Array(all.to_vec()).to_string();
        let same = message(9, 3, "7");
        let texts = Known::Texts(&[(265, "43", "37")]);
        let of = |at: u64, says: &str| list(&[same.clone(), message(at, 3, says)]);
        assert!(texts.is_all(IN_ANY_ORDER, &of(265, "43"), &of(265, "37")));
        assert!(!texts.is_all(IN_ANY_ORDER, &of(265, "43"), &of(265, "36")));
        assert!(!texts.is_all(IN_ANY_ORDER, &of(265, "44"), &of(265, "37")));
        assert!(!texts.is_all(IN_ANY_ORDER, &of(267, "43"), &of(267, "37")));
        assert!(!texts.is_all(IN_ANY_ORDER, &of(265, "43"), &of(267, "37")));
        assert!(!texts.is_all(IN_ANY_ORDER, &of(265, "37"), &of(265, "43")));
        assert!(!texts.is_all("textDocument/hover", &of(265, "43"), &of(265, "37")));
        assert!(!texts.is_all(
            IN_ANY_ORDER,
            &of(265, "43"),
            &list(&[message(265, 3, "37")])
        ));
        let worse = list(&[same.clone(), message(265, 1, "37")]);
        assert!(!texts.is_all(IN_ANY_ORDER, &of(265, "43"), &worse));
        let only = Known::Only(&[(78, 3, "found"), (75, 1, "other")]);
        let (found, other) = (message(78, 3, "found"), message(75, 1, "other"));
        let both = list(&[found.clone(), other.clone()]);
        assert!(only.is_all(IN_ANY_ORDER, "[]", &both));
        assert!(!only.is_all(IN_ANY_ORDER, &list(&[same.clone()]), &both));
        assert!(!only.is_all(IN_ANY_ORDER, "[]", &list(&[found.clone()])));
        assert!(!only.is_all(
            IN_ANY_ORDER,
            "[]",
            &list(&[found.clone(), other.clone(), same.clone()])
        ));
        assert!(!only.is_all(
            IN_ANY_ORDER,
            "[]",
            &list(&[found.clone(), message(75, 2, "other")])
        ));
        assert!(!only.is_all(IN_ANY_ORDER, &both, "[]"));
        assert!(is_known(
            "try_heartbeats.lean",
            IN_ANY_ORDER,
            "",
            "[]",
            &both_known()
        ));
        assert!(!is_known(
            "another.lean",
            IN_ANY_ORDER,
            "",
            "[]",
            &both_known()
        ));
    }

    /// Both messages that are known of `try_heartbeats.lean`, as an answer.
    fn both_known() -> String {
        let of = |(_, k): &(&str, Known)| match k {
            Known::Only(texts) => Some(texts.to_vec()),
            _ => None,
        };
        let texts = KNOWN.iter().filter(|(f, _)| *f == "try_heartbeats.lean");
        let texts = texts.filter_map(of).flatten();
        let all = texts.map(|(line, severity, says)| json!({"message": {"text": says}, "severity": severity, "range": {"start": {"line": line - 1}}}));
        Value::Array(all.collect()).to_string()
    }

    /// spec 042 FR12: a `match`'s type that slean doesn't lose is known where stock Lean's code shows none, in this direction, behind `cases x : `, and
    /// where nothing else differs.
    #[test]
    fn a_known_type_of_a_match_excuses_itself_alone() {
        let shown = |line: &str, ty: &str, code: &str| {
            let parts = [line, ty, code].map(|t| json!({"text": t}));
            json!([{"message": {"append": parts}, "severity": 3}]).to_string()
        };
        let cases = "def f x.1 : ◾ :=\n  cases x.1 : ";
        let known = |a: &str, b: &str| is_known("lcnf2.lean", IN_ANY_ORDER, "", a, b);
        let stock = shown(cases, "lcErased", "\n  | A => ◾");
        for ty in ["lcAny", "tobj"] {
            let slean = shown(cases, ty, "\n  | A => ◾");
            assert!(known(&stock, &slean));
            assert!(!known(&slean, &stock));
            assert!(!is_known("lcnf.lean", IN_ANY_ORDER, "", &stock, &slean));
            let hover = "textDocument/hover";
            assert!(!is_known("lcnf2.lean", hover, "", &stock, &slean));
            assert!(!known(&stock, &shown(cases, ty, "\n  | A => x.1")));
            for other in ["def f x.1 : ", "cases x.1 : A\n  let y : ", "  cases x.1 "] {
                let stock = shown(other, "lcErased", "");
                assert!(!known(&stock, &shown(other, ty, "")), "{other}");
            }
        }
        assert!(!known(&stock, &shown(cases, "UInt8", "\n  | A => ◾")));
        let longer = shown(cases, "lcAny", "\n  | A => ◾").replacen("[{", "[{\"a\": 1, ", 1);
        assert!(!known(&stock, &longer));
    }

    /// spec 042 FR12: known entries of an outline are those alone, all of them and each once, beside everything that stock Lean has, in its order.
    #[test]
    fn known_entries_excuse_themselves_alone() {
        let entry = |name: &str, first: u64, last: u64| json!({"name": name, "kind": 6, "range": {"start": {"line": first - 1, "character": 0}, "end": {"line": last - 1, "character": 8}}});
        let list = |all: &[&Value]| Value::Array(all.iter().map(|v| (*v).clone()).collect());
        let list = |all: &[&Value]| list(all).to_string();
        let (a, z) = (entry("cdot", 29, 36), entry("next", 60, 66));
        let (have, or) = (entry("def", 39, 46), entry("def", 68, 75));
        let file = "incrementalCombinator.lean";
        let is = |r: &[&Value], s: &[&Value]| is_known(file, OUTLINE, "", &list(r), &list(s));
        assert!(is(&[&a, &z], &[&a, &have, &z, &or]));
        for other in [
            &[&a, &have, &z][..],
            &[&a, &z, &or],
            &[&a, &z],
            &[&a, &have, &or],
            &[&z, &have, &a, &or],
            &[&a, &have, &have, &z, &or],
            &[&a, &have, &z, &or, &entry("def", 80, 81)],
            &[&a, &entry("def", 39, 47), &z, &or],
            &[&a, &entry("have", 39, 46), &z, &or],
        ] {
            assert!(!is(&[&a, &z], other), "{}", list(other));
        }
        assert!(!is(&[&a, &have, &z, &or], &[&a, &z]));
        let (r, s) = (list(&[&a, &z]), list(&[&a, &have, &z, &or]));
        assert!(!is_known("another.lean", OUTLINE, "", &r, &s));
        assert!(!is_known(file, IN_ANY_ORDER, "", &r, &s));
    }

    /// spec 042 FR12: a known offer is that one alone, at its places, where stock Lean has none.
    #[test]
    fn a_known_offer_excuses_itself_alone() {
        let title = "Update #guard_msgs with generated message";
        let offer = |title: &str, by: &str| json!({"title": title, "kind": "quickfix", "data": {"providerName": by}});
        let by = "Lean.CodeAction.cmdCodeActionProvider";
        let list = |all: &[Value]| Value::Array(all.to_vec()).to_string();
        let one = list(&[offer(title, by)]);
        assert!(is_offer(&one, title));
        assert!(!is_offer("[]", title));
        assert!(!is_offer(&list(&[offer("another", by)]), title));
        assert!(!is_offer(&list(&[offer(title, "another")]), title));
        assert!(!is_offer(
            &list(&[offer(title, by), offer(title, by)]),
            title
        ));
        assert!(is_known("3554.lean", OFFERS, "7:0", "[]", &one));
        assert!(!is_known("3554.lean", OFFERS, "8:0", "[]", &one));
        assert!(!is_known("3554.lean", OFFERS, "7:0", &one, "[]"));
        assert!(!is_known("3554.lean", OFFERS, "7:0", &one, &one));
        assert!(!is_known(
            "3554.lean",
            "textDocument/hover",
            "7:0",
            "[]",
            &one
        ));
        assert!(!is_known("another.lean", OFFERS, "7:0", "[]", &one));
    }

    /// spec 042 FR12: a seed always picks the same files, as many as asked for, and another seed others.
    #[test]
    fn a_seed_picks_its_files() {
        let files: Vec<PathBuf> = (0..100).map(|i| format!("/t/{i:03}.lean").into()).collect();
        let some = sample(files.clone(), 10, 7);
        assert_eq!(some.len(), 10);
        assert_eq!(some, sample(files.clone(), 10, 7));
        assert_ne!(some, sample(files.clone(), 10, 8));
        assert!(some.is_sorted() && some.iter().all(|f| files.contains(f)));
        assert_eq!(sample(files.clone(), 1000, 7), files);
    }

    /// spec 042 FR12: an answer is a difference only when every reference gave another one, and
    /// the same only when every reference gave it: one the references disagree on is neither.
    #[test]
    fn an_answer_the_references_disagree_on_is_no_difference() {
        assert_eq!(verdict(&["a", "a"], "a"), Verdict::Same);
        assert_eq!(verdict(&["a", "a", "a"], "b"), Verdict::Different);
        assert_eq!(verdict(&["a", "b"], "a"), Verdict::Among);
        assert_eq!(verdict(&["a", "a", "b"], "b"), Verdict::Among);
        assert_eq!(verdict(&["a", "b"], "c"), Verdict::Beside);
    }

    /// spec 042 FR12: a file's messages in another order are counted apart; one more, one less, or one twice is a difference.
    #[test]
    fn the_order_of_the_messages_is_no_difference() {
        let list = |m: &[&str]| normalize(&json!(m), "/r");
        assert!(same_messages(
            &list(&["a", "b", "b"]),
            &list(&["b", "a", "b"])
        ));
        assert!(!same_messages(
            &list(&["a", "b", "b"]),
            &list(&["a", "a", "b"])
        ));
        assert!(!same_messages(&list(&["a", "b"]), &list(&["a"])));
        assert!(!same_messages(&unanswered(), &unanswered()));
        assert!(!same_messages(r#"{"a":1}"#, r#"{"a":1}"#));
        for (others, asked, is) in [
            (0, 0, true),
            (2, 60, true),
            (3, 60, false),
            (7, 700, true),
            (8, 700, false),
        ] {
            assert_eq!(order_is_chance(others, asked), is, "{others} of {asked}");
        }
    }

    /// spec 042 FR12: a file that nobody finishes in time has nothing to compare; one that slean alone doesn't finish, or the reference alone, is
    /// an error, and so is every other end.
    #[test]
    fn a_file_that_nobody_finishes_is_counted_apart() {
        let file = Path::new("/t/a.lean");
        let late = || Err::<u8, String>(Lsp::TIMED_OUT.to_string());
        let exited = || Err::<u8, String>("the server exited".to_string());
        assert_eq!(all_or_none(file, [late(), late(), late()]), Ok(None));
        assert_eq!(
            all_or_none(file, [Ok(1), Ok(2), Ok(3)]),
            Ok(Some([1, 2, 3]))
        );
        for answers in [
            [Ok(1), Ok(2), late()],
            [Ok(1), late(), late()],
            [late(), late(), Ok(3)],
            [late(), late(), exited()],
        ] {
            assert!(all_or_none(file, answers).is_err());
        }
    }

    /// spec 042 FR12: an answer that comes from nobody in time is no agreement, and one that only slean doesn't give is a difference.
    #[test]
    fn no_answer_in_time_is_no_agreement() {
        let late = unanswered();
        assert_eq!(late, normalize(&json!(Lsp::TIMED_OUT), "/r"));
        assert_eq!(verdict(&[&late, &late], &late), Verdict::Unanswered);
        assert_eq!(verdict(&["a", "a"], &late), Verdict::Different);
        assert_eq!(verdict(&["a", &late], &late), Verdict::Among);
    }

    /// spec 042 FR12: answers compare up to generated names, RPC references, session ids, a
    /// panic's backtrace and the toolchain's directory, and not up to anything else.
    #[test]
    fn answers_compare_up_to_names_references_and_toolchains() {
        let a = json!({"z": 1, "p": "14", "uri": "file:///r/src/lean/Init/Prelude.lean", "g": "⊢ Sort ?u.4 _uniq.62.3"});
        let b = json!({"g": "⊢ Sort ?u.9 _uniq.7", "uri": "file:///s/src/lean/Init/Prelude.lean", "p": "3", "z": 1});
        assert_eq!(normalize(&a, "/r"), normalize(&b, "/s"));
        let c =
            json!({"g": "⊢ Type", "uri": "file:///s/src/lean/Init/Prelude.lean", "p": "3", "z": 1});
        assert_ne!(normalize(&a, "/r"), normalize(&c, "/s"));
        // Whether two places have one name, or two, is compared, and in a list of messages in each by itself.
        let of = |v: Value| normalize(&v, "/r");
        let pair = |a: &str, b: &str| json!({"a": [a, "x"], "b": b});
        assert_eq!(
            of(pair("?m.7", "?m.7 : ?u.2")),
            of(pair("?m.1", "?m.1 : ?u.1"))
        );
        assert_ne!(of(pair("?m.7", "?m.7")), of(pair("?m.1", "?m.2")));
        assert_eq!(of(json!(["?m.7", "?m.7"])), of(json!(["?m.1", "?m.2"])));
        let panics =
            |stack: &str| json!(format!("PANIC at f M:1:2: no\nbacktrace:\n{stack}\nafter"));
        let stock = "/r/lib/libleanshared.so(lean_panic_fn+0x9e) [0x7f1]\n/r/bin/lean() [0x4]";
        assert_eq!(of(panics(stock)), of(panics("(stack trace unavailable)")));
    }
}
