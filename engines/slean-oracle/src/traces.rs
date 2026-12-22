//! Comparing the steps slean and stock Lean take, not only what they answer: `cargo xtask oracle
//! <corpus> --traces <class>[,<class>…]` runs every `.lean` test of the corpus on both sides with
//! those trace classes on, and compares the traces as trees (spec 040 FR94).
//!
//! Lean prints a command's traces as messages of kind `trace`, one for each source position, each
//! a forest: a line `[Meta.isDefEq] ✅️ a =?= b` for a step, the steps it took indented under it. A
//! step's generated IDs (`?m.12`) are compared without their numbers: a skipped step shifts every
//! number after it (spec 001 DEC-9 lets the numbers differ), and the trees say which step it was.

use std::collections::BTreeMap;
use std::fmt::Write as _;

/// One step: its trace class, whether it succeeded, what it says, and the steps it took.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub class: String,
    pub outcome: Option<Outcome>,
    pub text: String,
    pub under: Vec<Step>,
}

/// The mark Lean puts before a finished step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Success,
    Failure,
    Exception,
}

const MARKS: [(&str, Outcome); 3] = [
    ("✅️", Outcome::Success),
    ("❌️", Outcome::Failure),
    ("💥️", Outcome::Exception),
];

impl Step {
    /// The steps of this tree, itself included.
    pub fn size(&self) -> usize {
        1 + self.under.iter().map(Step::size).sum::<usize>()
    }

    fn same_question(&self, o: &Step) -> bool {
        self.class == o.class && self.text == o.text
    }

    fn line(&self) -> String {
        let mark = MARKS
            .iter()
            .find(|(_, k)| Some(*k) == self.outcome)
            .map_or(String::new(), |(m, _)| format!("{m} "));
        format!("[{}] {mark}{}", self.class, self.text)
    }
}

/// Where a message is: its start and end, as (line, column).
pub type Place = ((u64, u64), (u64, u64));

/// The traces of one run, by place, in the order the file has them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Traces {
    pub at: BTreeMap<Place, Vec<Step>>,
    /// The messages of another kind, as printed.
    pub other: Vec<String>,
}

/// A generated ID's number dropped: `?m.12`, `?u.3`, `_uniq.7`, `_fvar.9`.
fn without_id_numbers(s: &str) -> String {
    let b = s.as_bytes();
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < b.len() {
        let starts_word = i == 0 || !word(b[i - 1]);
        let name_end = if b[i] == b'?' {
            let mut j = i + 1;
            while j < b.len() && word(b[j]) {
                j += 1;
            }
            (j > i + 1).then_some(j)
        } else if starts_word {
            ["_uniq", "_fvar"]
                .iter()
                .find(|p| s[i..].starts_with(**p))
                .map(|p| i + p.len())
        } else {
            None
        };
        if let Some(j) = name_end
            && b.get(j) == Some(&b'.')
            && b.get(j + 1).is_some_and(u8::is_ascii_digit)
        {
            out.push_str(&s[i..j]);
            i = j + 1;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            continue;
        }
        let n = s[i..].chars().next().map_or(1, char::len_utf8);
        out.push_str(&s[i..i + n]);
        i += n;
    }
    out
}

/// A line's indentation, class and text, if it opens a step.
fn opening(line: &str) -> Option<(usize, &str, &str)> {
    let rest = line.trim_start_matches(' ');
    let depth = (line.len() - rest.len()) / 2;
    let rest = rest.strip_prefix('[')?;
    let end = rest.find(']')?;
    let class = &rest[..end];
    let is_class = class.contains('.')
        && class
            .split('.')
            .all(|p| !p.is_empty() && p.chars().all(|c| c.is_alphanumeric() || c == '_'));
    let text = &rest[end + 1..];
    (is_class && (text.is_empty() || text.starts_with(' '))).then(|| (depth, class, text.trim()))
}

/// The forest a trace message holds.
pub fn parse_forest(data: &str) -> Vec<Step> {
    // The open steps, outermost first, each under the one before it.
    let mut open: Vec<Step> = vec![];
    let mut top: Vec<Step> = vec![];
    let close = |open: &mut Vec<Step>, top: &mut Vec<Step>, to: usize| {
        while open.len() > to {
            let s = open.pop().expect("an open step");
            match open.last_mut() {
                Some(p) => p.under.push(s),
                None => top.push(s),
            }
        }
    };
    for line in data.lines() {
        if let Some((depth, class, text)) = opening(line) {
            close(&mut open, &mut top, depth);
            let (outcome, text) = MARKS
                .iter()
                .find_map(|(m, k)| Some((Some(*k), text.strip_prefix(m)?.trim_start())))
                .unwrap_or((None, text));
            open.push(Step {
                class: class.to_string(),
                outcome,
                text: without_id_numbers(text),
                under: vec![],
            });
        } else if let Some(s) = open.last_mut() {
            // A step's message over several lines.
            s.text.push(' ');
            s.text.push_str(&without_id_numbers(line.trim()));
        }
    }
    close(&mut open, &mut top, 0);
    top
}

/// The traces in the output of `lean --json`.
pub fn parse(output: &str) -> Traces {
    let mut t = Traces::default();
    for line in output.lines().filter(|l| l.starts_with('{')) {
        let Ok(m) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if m["kind"] != "trace" {
            t.other.push(line.to_string());
            continue;
        }
        let at = |k: &str| {
            let p = if m[k].is_null() { &m["pos"] } else { &m[k] };
            (
                p["line"].as_u64().unwrap_or(0),
                p["column"].as_u64().unwrap_or(0),
            )
        };
        t.at.entry((at("pos"), at("endPos")))
            .or_default()
            .extend(parse_forest(m["data"].as_str().unwrap_or("")));
    }
    t
}

/// How a step differs.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub enum Kind {
    /// Stock Lean takes the step, slean's trace does not have it.
    Missing,
    /// slean's trace has a step stock Lean's does not.
    Extra,
    /// The same step ends differently.
    Outcome,
    /// Another step in its place.
    Changed,
}

/// One place where the trees differ, the steps above it outermost first.
#[derive(Clone, Debug)]
pub struct Difference {
    pub place: Place,
    pub above: Vec<String>,
    pub kind: Kind,
    pub class: String,
    pub stock: Option<String>,
    pub slean: Option<String>,
    /// The steps the difference takes in: the missing or extra tree's.
    pub steps: usize,
}

impl std::fmt::Display for Difference {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let ((l, c), _) = self.place;
        writeln!(f, "at {l}:{c}, {:?} ({} step(s)):", self.kind, self.steps)?;
        let mut pad = String::from("  ");
        for a in &self.above {
            writeln!(f, "{pad}{a}")?;
            pad.push_str("  ");
        }
        for (sign, s) in [('-', &self.stock), ('+', &self.slean)] {
            if let Some(s) = s {
                writeln!(f, "{sign}{}{s}", &pad[1..])?;
            }
        }
        Ok(())
    }
}

/// The largest table [`matching`] fills.
const TABLE: usize = 4_000_000;

/// Pairs of equal questions of `a` and `b`, in order: the longest common subsequence, or, for lists
/// too long for its table, each step with the next equal one.
fn matching(a: &[Step], b: &[Step]) -> Vec<(usize, usize)> {
    let mut pre = 0;
    while pre < a.len() && pre < b.len() && a[pre].same_question(&b[pre]) {
        pre += 1;
    }
    let mut suf = 0;
    while suf < a.len() - pre
        && suf < b.len() - pre
        && a[a.len() - 1 - suf].same_question(&b[b.len() - 1 - suf])
    {
        suf += 1;
    }
    let (ma, mb) = (&a[pre..a.len() - suf], &b[pre..b.len() - suf]);
    let mut out: Vec<(usize, usize)> = (0..pre).map(|i| (i, i)).collect();
    let (n, m) = (ma.len(), mb.len());
    if n > 0 && m > 0 && n.saturating_mul(m) <= TABLE {
        let w = m + 1;
        let mut t = vec![0u32; (n + 1) * w];
        for i in (0..n).rev() {
            for j in (0..m).rev() {
                t[i * w + j] = if ma[i].same_question(&mb[j]) {
                    t[(i + 1) * w + j + 1] + 1
                } else {
                    t[(i + 1) * w + j].max(t[i * w + j + 1])
                };
            }
        }
        let (mut i, mut j) = (0, 0);
        while i < n && j < m {
            if ma[i].same_question(&mb[j]) {
                out.push((pre + i, pre + j));
                (i, j) = (i + 1, j + 1);
            } else if t[(i + 1) * w + j] >= t[i * w + j + 1] {
                i += 1;
            } else {
                j += 1;
            }
        }
    } else {
        let mut j = 0;
        for (i, s) in ma.iter().enumerate() {
            if let Some(k) = mb[j..].iter().position(|x| s.same_question(x)) {
                out.push((pre + i, pre + j + k));
                j += k + 1;
            }
        }
    }
    out.extend((0..suf).map(|k| (a.len() - suf + k, b.len() - suf + k)));
    out
}

fn compare_forests(
    place: Place,
    above: &mut Vec<String>,
    a: &[Step],
    b: &[Step],
    out: &mut Vec<Difference>,
) {
    let pairs = matching(a, b);
    let (mut i, mut j) = (0, 0);
    for (x, y) in pairs.into_iter().chain([(a.len(), b.len())]) {
        // The steps between two pairs: those of the same class in the same place are one step that
        // says something else, the rest are missing or extra.
        let (ga, gb) = (&a[i..x], &b[j..y]);
        let mut taken = vec![false; gb.len()];
        for s in ga {
            let other = (ga.len() == gb.len())
                .then(|| (0..gb.len()).find(|&k| !taken[k] && gb[k].class == s.class))
                .flatten();
            if let Some(k) = other {
                taken[k] = true;
            }
            out.push(Difference {
                place,
                above: above.clone(),
                kind: if other.is_some() {
                    Kind::Changed
                } else {
                    Kind::Missing
                },
                class: s.class.clone(),
                stock: Some(s.line()),
                slean: other.map(|k| gb[k].line()),
                steps: s.size(),
            });
        }
        for (k, s) in gb.iter().enumerate().filter(|(k, _)| !taken[*k]) {
            let _ = k;
            out.push(Difference {
                place,
                above: above.clone(),
                kind: Kind::Extra,
                class: s.class.clone(),
                stock: None,
                slean: Some(s.line()),
                steps: s.size(),
            });
        }
        if x == a.len() {
            break;
        }
        let (s, t) = (&a[x], &b[y]);
        if s.outcome != t.outcome {
            out.push(Difference {
                place,
                above: above.clone(),
                kind: Kind::Outcome,
                class: s.class.clone(),
                stock: Some(s.line()),
                slean: Some(t.line()),
                steps: 1,
            });
        }
        above.push(s.line());
        compare_forests(place, above, &s.under, &t.under, out);
        above.pop();
        (i, j) = (x + 1, y + 1);
    }
}

/// Every difference between stock Lean's traces and slean's, in the file's order.
pub fn differences(stock: &Traces, slean: &Traces) -> Vec<Difference> {
    let mut out = vec![];
    let places: std::collections::BTreeSet<&Place> =
        stock.at.keys().chain(slean.at.keys()).collect();
    let none = vec![];
    for p in places {
        compare_forests(
            *p,
            &mut vec![],
            stock.at.get(p).unwrap_or(&none),
            slean.at.get(p).unwrap_or(&none),
            &mut out,
        );
    }
    out
}

/// How often a question was answered each way: `✅️`, `❌️`, `💥️`.
pub type Answers = [usize; 3];

/// A question both sides ask and answer differently: one gives an answer the other never does, or
/// they ask it as often and the answers are not the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Disagreement {
    pub question: String,
    pub stock: Answers,
    pub slean: Answers,
}

/// `s` with every metavariable `?`: a step that names them otherwise is the same question.
fn without_mvar_names(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut it = s.chars().peekable();
    while let Some(c) = it.next() {
        out.push(c);
        if c == '?' {
            while it.peek().is_some_and(|c| {
                c.is_alphanumeric() || matches!(c, '_' | '✝' | '¹' | '²' | '³' | '⁰'..='⁹')
            }) {
                it.next();
            }
        }
    }
    out
}

/// Every step with an outcome, wherever it is in the trees, and how often it ended each way.
fn answers(t: &Traces) -> BTreeMap<String, Answers> {
    fn walk(s: &Step, out: &mut BTreeMap<String, Answers>) {
        if let Some(o) = s.outcome {
            let q = format!("[{}] {}", s.class, without_mvar_names(&s.text));
            out.entry(q).or_default()[o as usize] += 1;
        }
        s.under.iter().for_each(|s| walk(s, out));
    }
    let mut out = BTreeMap::new();
    t.at.values().flatten().for_each(|s| walk(s, &mut out));
    out
}

/// The questions both sides ask, whatever their order and the names of their metavariables, with
/// different answers ([`Disagreement`]): a wrong answer, or questions that print the same (their
/// implicit arguments, or what their metavariables may be assigned, are not shown).
pub fn disagreements(stock: &Traces, slean: &Traces) -> Vec<Disagreement> {
    let slean = answers(slean);
    answers(stock)
        .into_iter()
        .filter_map(|(question, stock)| {
            let slean = *slean.get(&question)?;
            let as_often = stock.iter().sum::<usize>() == slean.iter().sum::<usize>();
            let other = (0..3).any(|i| (stock[i] == 0) != (slean[i] == 0));
            (other || (as_often && stock != slean)).then_some(Disagreement {
                question,
                stock,
                slean,
            })
        })
        .collect()
}

/// [`differences`] of two runs whose steps are at other places, or in another order: slean's native
/// elaborator records a whole term's steps at the term. A question (a step at the top of a trace) is
/// compared with one of the same text wherever it is, whatever its metavariables are called; the
/// questions with the same steps go first.
pub fn differences_anywhere(stock: &Traces, slean: &Traces) -> Vec<Difference> {
    fn plain(s: &Step) -> Step {
        Step {
            class: s.class.clone(),
            outcome: s.outcome,
            text: without_mvar_names(&s.text),
            under: s.under.iter().map(plain).collect(),
        }
    }
    let list = |t: &Traces| -> Vec<(Place, Step)> {
        t.at.iter()
            .flat_map(|(p, v)| v.iter().map(|s| (*p, plain(s))))
            .collect()
    };
    let (mut a, mut b) = (list(stock), list(slean));
    // Each of `a` with one of `b` that `key` says is the same, the nearest place first; those of
    // both left without.
    fn pair<K: std::hash::Hash + Eq>(
        a: &mut Vec<(Place, Step)>,
        b: &mut Vec<(Place, Step)>,
        key: impl Fn(&Step) -> K,
    ) -> Vec<(Place, Step, Step)> {
        let mut at: std::collections::HashMap<K, BTreeMap<Place, Vec<usize>>> = Default::default();
        for (i, (p, s)) in b.iter().enumerate().rev() {
            at.entry(key(s)).or_default().entry(*p).or_default().push(i);
        }
        let mut taken = vec![false; b.len()];
        let (mut left, mut out) = (vec![], vec![]);
        for (p, s) in a.drain(..) {
            let found = at.get_mut(&key(&s)).and_then(|m| {
                let line = |q: &Place| q.0.0.abs_diff(p.0.0);
                let near = m
                    .range(p..)
                    .next()
                    .into_iter()
                    .chain(m.range(..p).next_back())
                    .min_by_key(|(q, _)| line(q))
                    .map(|(q, _)| *q)?;
                let v = m.get_mut(&near).expect("a place with a question");
                let i = v.pop().expect("a question");
                if v.is_empty() {
                    m.remove(&near);
                }
                Some(i)
            });
            match found {
                Some(i) => {
                    taken[i] = true;
                    out.push((p, s, b[i].1.clone()));
                }
                None => left.push((p, s)),
            }
        }
        *a = left;
        let mut i = 0;
        b.retain(|_| {
            i += 1;
            !taken[i - 1]
        });
        out
    }
    fn whole(s: &Step, out: &mut String) {
        let _ = write!(out, "[{}]{:?} {}(", s.class, s.outcome, s.text);
        s.under.iter().for_each(|s| whole(s, out));
        out.push(')');
    }
    pair(&mut a, &mut b, |s| {
        let mut k = String::new();
        whole(s, &mut k);
        k
    });
    let mut out = vec![];
    for (p, s, t) in pair(&mut a, &mut b, |s| (s.class.clone(), s.text.clone())) {
        compare_forests(p, &mut vec![], &[s], &[t], &mut out);
    }
    for (p, s) in a {
        compare_forests(p, &mut vec![], &[s], &[], &mut out);
    }
    for (p, s) in b {
        compare_forests(p, &mut vec![], &[], &[s], &mut out);
    }
    out.sort_by_key(|d| d.place);
    out
}

/// Why the run that recorded its steps did not take the path of the one that did not, each given by
/// its output and the answers of slean's engines (`SLEAN_LOG=engine-answers`): an engine answered
/// another number of questions, or the messages but for the traces are not the same.
pub fn another_path(plain: (&str, &str), traced: (&str, &str)) -> Option<String> {
    if plain.1.is_empty() {
        return Some("the run without the traces printed no engine's answers".into());
    }
    let first = |a: Vec<String>, b: Vec<String>| -> Option<String> {
        let none = "nothing".to_string();
        (0..a.len().max(b.len()))
            .map(|i| (a.get(i).unwrap_or(&none), b.get(i).unwrap_or(&none)))
            .find(|(x, y)| x != y)
            .map(|(x, y)| format!("{x} without the traces, {y} with them"))
    };
    // Each process of a run adds its own lines.
    let sums = |s: &str| -> Vec<String> {
        let mut n: BTreeMap<&str, u64> = BTreeMap::new();
        for (what, k) in s.lines().filter_map(|l| l.rsplit_once(": ")) {
            *n.entry(what).or_default() += k.parse::<u64>().unwrap_or(0);
        }
        n.iter().map(|(what, k)| format!("{what}: {k}")).collect()
    };
    first(sums(plain.1), sums(traced.1))
        .or_else(|| first(parse(plain.0).other, parse(traced.0).other))
}

/// What a test's traces came to: its steps, and its differences by kind and class, those of a whole
/// question (a step at the top of a trace) apart from those of a step a question takes.
pub fn describe(
    stock: &Traces,
    slean: &Traces,
    ds: &[Difference],
    wrong: &[Disagreement],
) -> String {
    let steps = |t: &Traces| -> usize { t.at.values().flatten().map(Step::size).sum() };
    let mut by: BTreeMap<(Kind, bool, &str), (usize, usize)> = BTreeMap::new();
    for d in ds {
        let e = by
            .entry((d.kind, d.above.is_empty(), &d.class))
            .or_default();
        e.0 += 1;
        e.1 += d.steps;
    }
    let mut s = format!(
        "{} difference(s) in the traces; steps: stock {}, slean {}\n",
        ds.len(),
        steps(stock),
        steps(slean)
    );
    for ((k, whole, c), (n, steps)) in by {
        let what = if whole { "question" } else { "step" };
        let _ = writeln!(s, "  {k:?} {what} {c}: {n} ({steps} step(s))");
    }
    if let Some(d) = ds.first() {
        let _ = write!(s, "the first, {d}");
    }
    if !wrong.is_empty() {
        let _ = writeln!(
            s,
            "{} question(s) answered differently (✅️ ❌️ 💥️):",
            wrong.len()
        );
    }
    for w in wrong {
        let _ = writeln!(
            s,
            "  {} stock {:?}, slean {:?}",
            w.question, w.stock, w.slean
        );
    }
    s
}

/// A run's totals: the tests compared, the same and differing, and the differences of all of them by
/// kind and class, most tests first.
pub fn aggregate(results: &[crate::corpus::ItemResult]) -> Result<String, String> {
    use crate::corpus::Status;
    let count = |s: Status| results.iter().filter(|r| r.status == s).count();
    let (same, differ) = (count(Status::Pass), count(Status::Fail));
    // The steps of a test, on the two sides, from its report's first line.
    let steps_of = |d: &str| -> Option<(usize, usize)> {
        let (_, r) = d.lines().next()?.split_once("steps: stock ")?;
        let (a, b) = r.split_once(", slean ")?;
        Some((a.parse().ok()?, b.parse().ok()?))
    };
    let (mut stock, mut slean, mut none, mut one_side) = (0, 0, 0, 0);
    for (a, b) in results.iter().filter_map(|r| steps_of(&r.detail)) {
        stock += a;
        slean += b;
        none += (a == 0 && b == 0) as usize;
        one_side += ((a == 0) != (b == 0)) as usize;
    }
    if stock == 0 || slean == 0 {
        return Err(format!(
            "the traces compared nothing: stock printed {stock} steps, slean {slean}"
        ));
    }
    let mut by: BTreeMap<&str, (usize, usize, usize)> = BTreeMap::new();
    for r in results.iter().filter(|r| r.status == Status::Fail) {
        for (what, n, steps) in r.detail.lines().filter_map(parse_count) {
            let e = by.entry(what).or_default();
            e.0 += 1;
            e.1 += n;
            e.2 += steps;
        }
    }
    let mut rows: Vec<_> = by.into_iter().collect();
    rows.sort_by_key(|(k, (tests, ..))| (std::cmp::Reverse(*tests), *k));
    let mut s = format!(
        "traces: {} tests compared, {} take the same steps, {differ} differ ({one_side} with steps on one side only); not counted: {none} without a step on either side, {} out of time, {} that did not run\n\
         steps: stock {stock}, slean {slean}\n",
        same + differ - none,
        same - none,
        count(Status::Timeout),
        results.len() - same - differ - count(Status::Timeout)
    );
    if !rows.is_empty() {
        s.push_str("| difference | tests | places | steps |\n|---|--:|--:|--:|\n");
    }
    for (k, (tests, n, steps)) in rows {
        let _ = writeln!(s, "| {k} | {tests} | {n} | {steps} |");
    }
    Ok(s)
}

/// A line `  Missing Meta.isDefEq: 3 (12 step(s))` of [`describe`].
fn parse_count(line: &str) -> Option<(&str, usize, usize)> {
    let (what, rest) = line.strip_prefix("  ")?.split_once(": ")?;
    let (n, rest) = rest.split_once(" (")?;
    let steps = rest.strip_suffix(" step(s))")?;
    Some((what, n.parse().ok()?, steps.parse().ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn message(line: u64, data: &str) -> String {
        format!(
            "{}\n",
            serde_json::json!({
                "kind": "trace", "data": data,
                "pos": {"line": line, "column": 0}, "endPos": {"line": line, "column": 5}
            })
        )
    }

    const STOCK: &str = "[Meta.isDefEq] ✅️ ?m.3 =?= f x\n  [Meta.isDefEq] ?m.3 [assignable] =?= f x\n  [Meta.isDefEq] ✅️ Nat =?= Nat\n[Meta.isDefEq] ❌️ a =?= b";

    /// spec 040 FR94: a trace message is a forest, a step's lines its text, and the numbers of
    /// generated IDs are no part of it.
    #[test]
    fn a_message_is_a_forest_of_steps() {
        let f = parse_forest(STOCK);
        assert_eq!(f.len(), 2);
        assert_eq!(f[0].size(), 3);
        assert_eq!(f[0].outcome, Some(Outcome::Success));
        assert_eq!(f[0].text, "?m =?= f x");
        assert_eq!(f[0].under[0].outcome, None);
        assert_eq!(f[1].outcome, Some(Outcome::Failure));
        let g = parse_forest(
            "[Meta.synthInstance] ✅️ C\n    more\n  [Meta.synthInstance] new goal _uniq.12 [1, 2]",
        );
        assert_eq!(g[0].text, "C more");
        assert_eq!(g[0].under[0].text, "new goal _uniq [1, 2]");
        // Not a class: a list, or a word in brackets.
        assert_eq!(parse_forest("[x] =?= [y]").len(), 0);
    }

    /// spec 040 FR94: the same steps with other numbers are the same; a skipped step, an added
    /// one, another outcome and another text are each told, with the steps above them, and what
    /// comes after a skipped step still matches.
    #[test]
    fn differences_name_the_step_and_what_is_above_it() {
        let stock = parse(&message(4, STOCK));
        let same = parse(&message(4, &STOCK.replace("?m.3", "?m.71")));
        assert!(differences(&stock, &same).is_empty());

        let skipped = parse(&message(
            4,
            &STOCK.replace("  [Meta.isDefEq] ✅️ Nat =?= Nat\n", ""),
        ));
        let d = differences(&stock, &skipped);
        assert_eq!(d.len(), 1);
        assert_eq!((d[0].kind, d[0].steps), (Kind::Missing, 1));
        assert_eq!(d[0].above, ["[Meta.isDefEq] ✅️ ?m =?= f x"]);
        assert_eq!(differences(&skipped, &stock)[0].kind, Kind::Extra);

        let other = parse(&message(4, &STOCK.replace("❌️ a", "✅️ a")));
        assert_eq!(differences(&stock, &other)[0].kind, Kind::Outcome);
        let text = parse(&message(4, &STOCK.replace("a =?= b", "a =?= c")));
        assert_eq!(differences(&stock, &text)[0].kind, Kind::Changed);
        // A place only one side has.
        assert_eq!(differences(&stock, &Traces::default()).len(), 2);
    }

    /// spec 040 FR94: a question is answered differently when one side gives an answer the other never
    /// does, wherever the two ask it, however often, and whatever its metavariables are called; or
    /// when the two ask it as often, with other answers.
    #[test]
    fn a_question_answered_differently_is_told() {
        let stock = parse(&message(
            4,
            "[Meta.isDefEq] ✅️ ?a =?= b\n  [Meta.isDefEq] ❌️ c =?= d",
        ));
        let other =
            "[Meta.isDefEq] ❌️ c =?= d\n[Meta.isDefEq] ❌️ c =?= d\n[Meta.isDefEq] ✅️ ?m.4 =?= b";
        assert!(disagreements(&stock, &parse(&message(9, other))).is_empty());
        let wrong = parse(&message(9, &other.replacen("❌️", "✅️", 1)));
        assert_eq!(
            disagreements(&stock, &wrong),
            [Disagreement {
                question: "[Meta.isDefEq] c =?= d".into(),
                stock: [0, 1, 0],
                slean: [1, 1, 0],
            }]
        );
        let twice = |x: &str, y: &str| {
            let q = format!("[Meta.isDefEq] {x} c =?= d\n[Meta.isDefEq] {y} c =?= d\n");
            parse(&message(4, &(q + "[Meta.isDefEq] ✅️ c =?= d")))
        };
        assert_eq!(
            disagreements(&twice("❌️", "❌️"), &twice("✅️", "❌️")).len(),
            1
        );
        assert!(disagreements(&twice("❌️", "✅️"), &twice("✅️", "❌️")).is_empty());
        // One the other side never asks is no disagreement.
        assert!(disagreements(&stock, &Traces::default()).is_empty());
    }

    /// spec 040 FR94: at other places, in another order and with other names for its metavariables a
    /// question is the same one; one whose steps differ is compared with the nearest of its text.
    #[test]
    fn questions_match_wherever_they_are() {
        let stock = parse(&(message(4, STOCK) + &message(9, "[Meta.isDefEq] ✅️ ?n =?= x")));
        let moved = "[Meta.isDefEq] ✅️ ?m.4 =?= x\n".to_string() + STOCK;
        assert!(differences_anywhere(&stock, &parse(&message(6, &moved))).is_empty());
        assert!(!differences(&stock, &parse(&message(6, &moved))).is_empty());
        let shorter = moved.replace("\n  [Meta.isDefEq] ✅️ Nat =?= Nat", "");
        let d = differences_anywhere(&stock, &parse(&message(6, &shorter)));
        assert_eq!(d.len(), 1);
        assert_eq!((d[0].kind, d[0].above.len()), (Kind::Missing, 1));
    }

    /// spec 040 FR94: two runs take one path when each engine answered the same number of questions
    /// and the messages but for the traces are the same.
    #[test]
    fn a_path_is_what_the_engines_answered() {
        let answers = "isDefEq Engine: 5\nwhnf Engine: 3\n";
        let other = "{\"kind\":\"a\"}\n";
        let traced = other.to_string() + &message(3, STOCK);
        assert_eq!(another_path((other, answers), (&traced, answers)), None);
        let fewer = "isDefEq Engine: 4\nwhnf Engine: 3\n";
        let why = another_path((other, answers), (&traced, fewer)).unwrap();
        assert!(why.contains("isDefEq Engine: 4 with them"), "{why}");
        let why = another_path((other, answers), (&message(3, STOCK), answers)).unwrap();
        assert!(why.contains("nothing with them"), "{why}");
        assert!(
            another_path((other, ""), (other, ""))
                .unwrap()
                .contains("no engine")
        );
    }

    /// Lists past the table's size still align, each step with the next equal one.
    #[test]
    fn long_lists_align() {
        let step = |i: usize| Step {
            class: "Meta.isDefEq".into(),
            outcome: None,
            text: format!("t{i}"),
            under: vec![],
        };
        let a: Vec<Step> = (0..5000).map(step).collect();
        let b: Vec<Step> = (0..5000).filter(|i| i % 7 != 1).map(step).collect();
        let mut out = vec![];
        compare_forests(((1, 0), (1, 1)), &mut vec![], &a, &b, &mut out);
        assert_eq!(out.len(), a.len() - b.len());
        assert!(out.iter().all(|d| d.kind == Kind::Missing));
    }
}
