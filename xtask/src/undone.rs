//! `cargo xtask undone` (spec 036 FR14): what a merge of `main` took from a version branch.
//!
//! A version branch has text of its own where its Lean release differs from `main`'s. A merge that takes
//! `main`'s side of such a place gives the branch another release's rule, and nothing says so (Dec 19: the merge
//! for 1.7.0 undid eight rules of v4.37.0 that way, three of them found from outside: GitHub #33, #39,
//! #40). [`land`](crate::land) pushes no branch with such a place, unless [`LIST`]
//! says why it is meant.
//!
//! A branch's own change is what it has otherwise than its merge base with `main`, a text of its own or one left
//! out, but for what `main`'s file had since then: that came early from `main`. It is undone where nothing but
//! `main`'s text stands in its place, and it isn't as often elsewhere, beyond `main`'s, as it was. Texts are
//! compared without white space and comment lines. Two kinds are left out, since other checks find them: tests,
//! which ask the branch's own stock Lean, and attributes (`abi-verify`, `byname-check`). A whole file of the
//! branch's own that is gone is said, a test's too.
//!
//! And the other way round ([`left_out`]): a merge has `main`'s commits in its history, whatever became of their text. One of which the branch has less than half
//! has to be named by a message of the branch's own. (Dec 28: 1.26.0's merge into the 4.37 branches kept their older `pre-push`, which was right that day, and
//! didn't say so; nobody would ever have looked for it again.)

use crate::git::out as git_out;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::path::Path;

pub const USAGE: &str = "  undone [--before REV] [--head REV] [--main REV] [--write]
      The places where a version branch (HEAD) has main's text in place of its own since --before (default:
      origin's branch of this tree's Lean release), as after a merge of main (origin's). --write lists them, for
      a reason each, in specs/036-multi-version-compat/merged-away.tsv. And the commits of main's that came into its
      history since then without half of their text, and that no message of the branch's own names. A version
      branch's landing asks both (spec 036 FR14).
";

/// Why each place of a merge is meant: the branch's commit before it, then a line a place, its path, function
/// and [`Place::id`], and the reason. Another push's list counts for nothing.
const LIST: &str = "specs/036-multi-version-compat/merged-away.tsv";

/// Where a branch's port is.
const DIRS: [&str; 2] = ["engines", "ports"];

/// How long a text must be to be known without the lines around it.
const SAYS_ENOUGH: usize = 24;

/// Files by path.
type Files = HashMap<String, String>;

/// A place where the branch had text of its own, or had left `main`'s out, and has `main`'s.
#[derive(Debug)]
struct Place {
    path: String,
    function: String,
    /// The line it stood at, from 1.
    line: usize,
    had: String,
    has: String,
    /// How many places before it have the same function and texts.
    same: usize,
}

impl Place {
    /// Names it in [`LIST`]: by its function and texts, so that a line cannot excuse another change there.
    fn id(&self) -> String {
        let bare = |t: &str| bare(&t.lines().collect::<Vec<_>>());
        let (had, has) = (bare(&self.had), bare(&self.has));
        let (path, function, same) = (&self.path, &self.function, self.same);
        let digest = Sha256::digest(format!("{path}\0{function}\0{had}\0{has}\0{same}"));
        digest[..6].iter().map(|b| format!("{b:02x}")).collect()
    }
}

/// `lines` without white space and comment lines.
fn bare(lines: &[&str]) -> String {
    let code = lines.iter().filter(|l| !l.trim_start().starts_with("//"));
    code.flat_map(|l| l.chars().filter(|c| !c.is_whitespace()))
        .collect()
}

/// `range` of `lines` as it is looked for: alone where it [says enough](SAYS_ENOUGH), and with the nearest line of
/// code on each side.
struct Wanted {
    alone: Option<String>,
    between: String,
}

impl Wanted {
    fn new(lines: &[&str], range: &Range<usize>) -> Wanted {
        let code = |l: &&str| !bare(&[l]).is_empty();
        let before = lines[..range.start].iter().rev().find(|l| code(l));
        let after = lines[range.end..].iter().find(|l| code(l));
        let text = bare(&lines[range.clone()]);
        let side = |l: Option<&&str>| l.map_or(String::new(), |l| bare(&[l]));
        Wanted {
            between: format!("{}{text}{}", side(before), side(after)),
            alone: (text.len() >= SAYS_ENOUGH).then_some(text),
        }
    }
}

/// The lines of `a`'s and `b`'s files that `git diff` gives for each other, by path.
fn hunks(dir: &Path, a: &str, b: &str) -> Result<Hunks, String> {
    let mut args = vec!["diff", "-U0", "--histogram", "--no-renames", "--no-color"];
    args.extend(["--no-ext-diff", a, b, "--"]);
    args.extend(DIRS);
    let diff = git_out(dir, &args)?;
    let mut out: BTreeMap<String, Vec<_>> = BTreeMap::new();
    let mut path = String::new();
    let mut lines = diff.lines();
    while let Some(l) = lines.next() {
        if let Some(p) = l.strip_prefix("--- a/").or(l.strip_prefix("+++ b/")) {
            path = p.trim_end_matches('\t').to_string();
        }
        let Some(ranges) = l.strip_prefix("@@ -").and_then(|l| l.split(" @@").next()) else {
            continue;
        };
        let range = |r: &str| -> Option<Range<usize>> {
            let (start, n) = r.split_once(',').unwrap_or((r, "1"));
            let (start, n) = (start.parse::<usize>().ok()?, n.parse::<usize>().ok()?);
            // (an empty range is after its line)
            let from = if n == 0 { start } else { start - 1 };
            Some(from..from + n)
        };
        let both = ranges.split_once(" +").map(|(a, b)| (range(a), range(b)));
        let Some((Some(old), Some(new))) = both else {
            return Err(format!("git diff: {l}"));
        };
        for _ in 0..old.len() + new.len() {
            lines.next();
        }
        if path.ends_with(".rs") {
            out.entry(path.clone()).or_default().push([old, new]);
        }
    }
    Ok(out)
}

/// The Rust files of `rev` in [`DIRS`].
fn files(dir: &Path, rev: &str) -> Result<Files, String> {
    let mut out = Files::new();
    for d in DIRS {
        let all = crate::lean_src::files_at(dir, rev, d)?;
        let rust = all.into_iter().filter(|(p, _)| p.ends_with(".rs"));
        out.extend(rust.map(|(p, b)| (format!("{d}/{p}"), String::from_utf8_lossy(&b).into())));
    }
    Ok(out)
}

/// Every text that the files `paths` have or had in the history of `rev`, [`bare`].
fn ever(
    dir: &Path,
    rev: &str,
    paths: &BTreeSet<&str>,
) -> Result<HashMap<String, Vec<String>>, String> {
    if paths.is_empty() {
        return Ok(HashMap::new());
    }
    let mut args = vec![
        "log",
        "-m",
        "--raw",
        "--no-abbrev",
        "--no-renames",
        "--format=",
        rev,
        "--",
    ];
    args.extend(paths);
    let log = git_out(dir, &args)?;
    // `:<mode> <mode> <object before> <object> <kind>\t<path>`
    let mut seen = BTreeSet::new();
    for l in log.lines().filter(|l| l.starts_with(':')) {
        let (meta, path) = l.split_once('\t').ok_or("git log --raw: no path")?;
        for id in meta
            .split(' ')
            .skip(2)
            .take(2)
            .filter(|id| id.contains(|c| c != '0'))
        {
            seen.insert((path.to_string(), id.to_string()));
        }
    }
    let texts = crate::lean_src::objects(dir, seen.iter().map(|(_, id)| id.clone()).collect())?;
    let mut out: HashMap<String, Vec<String>> = HashMap::new();
    for ((path, _), text) in seen.into_iter().zip(texts) {
        let text = String::from_utf8_lossy(&text);
        let text = bare(&text.lines().collect::<Vec<_>>());
        out.entry(path).or_default().push(text);
    }
    Ok(out)
}

/// The function that line `at` is in, or the item.
fn function(lines: &[&str], at: usize) -> String {
    let word = |t: &str| -> String {
        let name = |c: &char| c.is_alphanumeric() || *c == '_';
        t.chars().take_while(name).collect()
    };
    for l in lines[..(at + 1).min(lines.len())].iter().rev() {
        let t = l.trim_start();
        if t.starts_with("//") {
            continue;
        }
        if let Some((before, name)) = t.split_once("fn ")
            && (before.is_empty() || before.ends_with(' '))
            && !word(name).is_empty()
        {
            return word(name);
        }
        let item = l.strip_prefix("pub ").unwrap_or(l);
        for kind in ["static ", "const ", "struct ", "enum ", "trait "] {
            if let Some(name) = item.strip_prefix(kind) {
                return word(name);
            }
        }
    }
    "-".into()
}

fn lines<'a>(files: &'a Files, path: &str) -> Vec<&'a str> {
    files.get(path).map_or(vec![], |t| t.lines().collect())
}

/// The lines that are a test item's (`#[cfg(test)]` to its end) or an attribute's.
fn found_elsewhere(lines: &[&str]) -> Vec<bool> {
    let mut found = vec![false; lines.len()];
    let test = |l: &str| l.starts_with("#[cfg(test)]") || l.starts_with("#[cfg(all(test");
    for i in (0..lines.len()).filter(|&i| test(lines[i])) {
        let ends = |l: &&str| l.starts_with('}') || (l.ends_with(';') && !l.starts_with(' '));
        let n = lines[i + 1..].iter().position(ends);
        found[i..n.map_or(lines.len(), |n| i + n + 2)].fill(true);
    }
    // (the brackets of an attribute that are open; those in its strings aren't its own)
    let mut open = 0;
    for (l, found) in lines.iter().zip(&mut found) {
        let mut rest = l.trim();
        while open > 0 || rest.starts_with("#[") {
            let mut quoted = false;
            let end = rest.char_indices().find(|&(_, c)| {
                quoted ^= c == '"';
                open += (c == '[' && !quoted) as usize;
                open -= (c == ']' && !quoted) as usize;
                c == ']' && !quoted && open == 0
            });
            rest = end.map_or("", |(i, _)| rest[i + 1..].trim_start());
            *found = rest.is_empty() || rest.starts_with("//");
            if rest.is_empty() {
                break;
            }
        }
    }
    found
}

/// Whether two ranges share a line, or touch where one is empty.
fn meets(a: &Range<usize>, b: &Range<usize>) -> bool {
    match a.is_empty() || b.is_empty() {
        true => a.start <= b.end && b.start <= a.end,
        false => a.start < b.end && b.start < a.end,
    }
}

/// Where `range` is on the other side of the hunks `all`, whole where one meets it.
fn through(all: &[[Range<usize>; 2]], range: &Range<usize>) -> Range<usize> {
    let (mut start, mut end) = (range.start, range.end);
    for [old, new] in all {
        if old.start <= range.start && (meets(old, range) || old.end <= range.start) {
            start = match meets(old, range) {
                true => new.start,
                false => new.end + (range.start - old.end),
            };
        }
        if old.start <= range.end && (meets(old, range) || old.end <= range.end) {
            end = new.end + range.end.saturating_sub(old.end);
        }
    }
    start..end.max(start)
}

/// The branch and `main` where they parted, and each of them now: the branch before its merge and after.
struct Merge {
    base: Files,
    before: Files,
    main: Files,
    head: Files,
    /// By path, the lines of `base` and `before` that differ, of `base` and `main`, of `main` and `head`.
    own: Hunks,
    moved: Hunks,
    kept: Hunks,
    /// Every text of `main`'s files since `base`, [`bare`].
    since: HashMap<String, Vec<String>>,
}

type Hunks = BTreeMap<String, Vec<[Range<usize>; 2]>>;

/// How often `text` stands in `file` ([`bare`]).
fn times(text: &str, file: &str) -> isize {
    memchr::memmem::find_iter(file.as_bytes(), text.as_bytes()).count() as isize
}

/// The places of the file `path` where the branch had a change of its own, and has `main`'s text. `everywhere` says
/// how often a text stands in all files of each of the four, in their order.
fn places_in(m: &Merge, path: &str, everywhere: &dyn Fn(&str) -> [isize; 4]) -> Vec<Place> {
    let four = [&m.base, &m.before, &m.main, &m.head];
    let [old, mine, theirs, new] = four.map(|f| lines(f, path));
    let whole = [&old, &mine, &theirs, &new].map(|l| bare(l));
    let of = |hunks: &'_ Hunks| hunks.get(path).cloned().unwrap_or_default();
    let (moved, kept) = (of(&m.moved), of(&m.kept));
    let elsewhere = found_elsewhere(&mine);
    let known: BTreeSet<String> = mine.iter().chain(&theirs).map(|l| bare(&[l])).collect();
    let mut found: Vec<Place> = Vec::new();
    for [was, own] in of(&m.own) {
        let text = bare(&mine[own.clone()]);
        if text == bare(&old[was.clone()]) || !own.is_empty() && own.clone().all(|i| elsewhere[i]) {
            continue;
        }
        // What stands there now: `main`'s text, or the branch's.
        let at = through(&moved, &was);
        let differs = kept.iter().filter(|[r, _]| meets(r, &at)).map(|[_, h]| h);
        let there = differs.cloned().reduce(|a, b| a.start..b.end);
        let shown = match &there {
            None if bare(&theirs[at.clone()]) == text => continue, // (`main` has it too)
            None => &theirs[at],
            Some(there) => {
                let has = bare(&new[there.clone()]);
                let written = |l: &&str| !known.contains(&bare(&[l]));
                if has.contains(&text) && (!text.is_empty() || has.is_empty())
                    || new[there.clone()].iter().any(written)
                {
                    continue; // (there still, or a third text, written for the merge)
                }
                &new[there.clone()]
            }
        };
        // It came early from `main`, or stands elsewhere now, beyond `main`'s as often as before. (Of a text left
        // out, the lines around it, which are neighbours then.)
        let wanted = Wanted::new(&mine, &own);
        let wanted = wanted.alone.as_ref().unwrap_or(&wanted.between);
        let of_base = times(wanted, &whole[0]);
        let early = |all: &Vec<String>| all.iter().any(|f| times(wanted, f) > of_base);
        let beyond =
            |[base, before, main, head]: [isize; 4]| before > base && head - main >= before - base;
        if !wanted.is_empty()
            && (m.since.get(path).is_some_and(early)
                || beyond([0, 1, 2, 3].map(|i| times(wanted, &whole[i])))
                || beyond(everywhere(wanted)))
        {
            continue;
        }
        let place = Place {
            path: path.to_string(),
            function: function(&mine, own.start),
            line: own.start + 1,
            had: mine[own].join("\n"),
            has: shown.join("\n"),
            same: 0,
        };
        let same =
            |p: &&Place| [&p.function, &p.had, &p.has] == [&place.function, &place.had, &place.has];
        let same = found.iter().filter(same).count();
        found.push(Place { same, ..place });
    }
    found
}

/// The files the branch added or changed, of any kind, that `head` has not: an added one is the branch's own only
/// where `main` never had its path, and a file whose exact contents are as many places in `head` as before was
/// moved, not lost.
fn files_gone(dir: &Path, [base, before, main, head]: [&str; 4]) -> Result<Vec<Place>, String> {
    let tree = |rev: &str| -> Result<BTreeMap<String, String>, String> {
        let all = git_out(dir, &["-c", "core.quotePath=false", "ls-tree", "-r", rev])?;
        // `<mode> <type> <object>\t<path>`
        let row = |l: &str| {
            let (meta, path) = l.split_once('\t')?;
            Some((path.to_string(), meta.split(' ').nth(2)?.to_string()))
        };
        Ok(all.lines().filter_map(row).collect())
    };
    let (was, had, has) = (tree(base)?, tree(before)?, tree(head)?);
    let count = |all: &BTreeMap<String, String>, id: &String| {
        all.values().filter(|other| *other == id).count()
    };
    let gone = had.iter().filter(|(path, id)| {
        was.get(*path) != Some(id) && !has.contains_key(*path) && count(&has, id) < count(&had, id)
    });
    let gone: Vec<(&String, &String)> = gone.collect();
    if gone.is_empty() {
        return Ok(Vec::new());
    }
    let added: Vec<&str> = gone
        .iter()
        .filter(|(path, _)| !was.contains_key(*path))
        .map(|(path, _)| path.as_str())
        .collect();
    let mains: BTreeSet<String> = if added.is_empty() {
        BTreeSet::new()
    } else {
        let mut args = vec![
            "-c",
            "core.quotePath=false",
            "log",
            "--name-only",
            "--format=",
            main,
            "--",
        ];
        args.extend(added);
        git_out(dir, &args)?.lines().map(str::to_string).collect()
    };
    let own = gone
        .into_iter()
        .filter(|(path, _)| was.contains_key(*path) || !mains.contains(path.as_str()));
    own.map(|(path, id)| {
        Ok(Place {
            path: path.clone(),
            function: "-".into(),
            line: 1,
            had: git_out(dir, &["cat-file", "blob", id])?,
            has: String::new(),
            same: 0,
        })
    })
    .collect()
}

/// The places where the branch at `before` had a change of its own, and `head`, after a merge of `main`, has
/// `main`'s text; and its own files that are gone.
fn places(dir: &Path, before: &str, head: &str, main: &str) -> Result<Vec<Place>, String> {
    let base = git_out(dir, &["merge-base", before, main])?;
    let merged = git_out(dir, &["merge-base", head, main])?;
    let own = hunks(dir, &base, before)?;
    let paths = own.keys().map(String::as_str).collect();
    let since = ever(dir, &format!("{base}..{main}"), &paths)?;
    let m = Merge {
        base: files(dir, &base)?,
        before: files(dir, before)?,
        main: files(dir, &merged)?,
        head: files(dir, head)?,
        moved: hunks(dir, &base, &merged)?,
        kept: hunks(dir, &merged, head)?,
        since,
        own,
    };
    let one = |f: &Files| -> Vec<String> {
        let texts = f.values().map(|t| bare(&t.lines().collect::<Vec<_>>()));
        texts.collect()
    };
    let all = std::cell::LazyCell::new(|| [&m.base, &m.before, &m.main, &m.head].map(one));
    let everywhere = |text: &str| {
        let in_all = |i: usize| all[i].iter().map(|f| times(text, f)).sum();
        [0, 1, 2, 3].map(in_all)
    };
    let of_code = m.own.keys().filter(|p| !p.contains("/tests/"));
    let mut found = files_gone(dir, [&base, before, main, head])?;
    let gone: BTreeSet<String> = found.iter().map(|p| p.path.clone()).collect();
    let of_code = of_code.filter(|p| !gone.contains(*p));
    found.extend(of_code.flat_map(|path| places_in(&m, path, &everywhere)));
    Ok(found)
}

/// Where the text of `main`'s commits is looked for: all that somebody writes, but for Lean's own sources, of which each version has its own, and pages.
const TEXTS: [&str; 6] = ["engines", "ports", "xtask", "proofs", "specs", "tests"];

/// A commit of `main`'s that's in a branch's history and hardly in its text.
#[derive(Debug, PartialEq)]
struct LeftOut {
    commit: String,
    subject: String,
    /// How many of its lines that `main` still has the branch lacks, and of how many.
    lacks: usize,
    of: usize,
    /// The file with the most of them.
    path: String,
}

impl std::fmt::Display for LeftOut {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let LeftOut {
            commit,
            subject,
            lacks,
            of,
            path,
        } = self;
        write!(
            f,
            "{} ({lacks} of {of} lines, {path} the most): {subject}",
            &commit[..10]
        )
    }
}

/// The commits of `main` that came into the branch between `before` and `head`, and of which `head` hasn't got half, where no message of the branch's own
/// commits since then names them by ten digits of their hash. A line counts that says enough to be known, that `main` still has, and that isn't a comment; `head` may have it in
/// any file. (A table has a row by version, so none of its lines count.)
fn left_out(dir: &Path, before: &str, head: &str, main: &str) -> Result<Vec<LeftOut>, String> {
    let [base, merged] = [before, head].map(|rev| git_out(dir, &["merge-base", rev, main]));
    let (base, merged) = (base?, merged?);
    if base == merged {
        return Ok(Vec::new());
    }
    let says = |l: &str| Some(bare(&[l])).filter(|l| l.len() >= SAYS_ENOUGH);
    let is_text = |path: &str| !path.ends_with(".tsv");
    let lines_of = |rev: &str| -> Result<HashSet<String>, String> {
        let mut all = HashSet::new();
        for d in TEXTS {
            let files = crate::lean_src::files_at(dir, rev, d)?;
            for (_, bytes) in files.iter().filter(|(path, _)| is_text(path)) {
                all.extend(String::from_utf8_lossy(bytes).lines().filter_map(says));
            }
        }
        Ok(all)
    };
    let (mains, heads) = (lines_of(&merged)?, lines_of(head)?);
    // (what a commit writes, one record each, `git log`'s own words first)
    let (range, format) = (format!("{base}..{merged}"), "--format=%x1e%H%x1f%s%x1f");
    let mut args = vec!["log", "--no-merges", "-p", "-U0", "--no-renames"];
    args.extend(["--no-color", "--no-ext-diff", format, &range, "--"]);
    args.extend(TEXTS);
    let log = git_out(dir, &args)?;
    let own = git_out(dir, &["log", "--format=%B", head, "--not", before, main])?;
    let mut out = Vec::new();
    for record in log.split('\x1e').filter(|r| !r.trim().is_empty()) {
        let mut parts = record.splitn(3, '\x1f');
        let (Some(commit), Some(subject), Some(diff)) = (parts.next(), parts.next(), parts.next())
        else {
            return Err(format!(
                "git log: {}",
                record.lines().next().unwrap_or_default()
            ));
        };
        let (mut path, mut of) = ("", 0);
        let mut lacks: BTreeMap<&str, usize> = BTreeMap::new();
        for l in diff.lines() {
            if let Some(p) = l.strip_prefix("+++ b/") {
                path = p;
            } else if is_text(path)
                && let Some(text) = l.strip_prefix('+').and_then(says)
                && mains.contains(&text)
            {
                of += 1;
                if !heads.contains(&text) {
                    *lacks.entry(path).or_default() += 1;
                }
            }
        }
        let most = lacks
            .iter()
            .max_by_key(|(_, n)| **n)
            .map(|(path, _)| path.to_string());
        let n: usize = lacks.values().sum();
        if let Some(path) = most
            && 2 * n > of
            && !own.contains(&commit[..10])
        {
            let (commit, subject) = (commit.to_string(), subject.to_string());
            out.push(LeftOut {
                commit,
                subject,
                lacks: n,
                of,
                path,
            });
        }
    }
    Ok(out)
}

/// The reasons in `list` ([`LIST`]'s text) by [`Place::id`], when it is of the branch's commit `before`.
fn reasons(list: &str, before: &str) -> BTreeMap<String, String> {
    let mut lines = list.lines();
    if lines.next().and_then(|l| l.strip_prefix("before\t")) != Some(before) {
        return BTreeMap::new();
    }
    let row = |l: &str| {
        let f: Vec<&str> = l.split('\t').collect();
        let [_, _, id, why] = f[..] else { return None };
        (why.trim().len() > 3).then(|| (id.to_string(), why.trim().to_string()))
    };
    lines.filter_map(row).collect()
}

/// Refuses `head`, the branch that was at `before`, when it has a place without a reason, or `main`'s commit without its text and without a word.
pub(crate) fn check(dir: &Path, before: &str, head: &str, main: &str) -> Result<(), String> {
    let wrong = [
        undone(dir, before, head, main),
        silent(dir, before, head, main),
    ];
    let wrong: Vec<String> = wrong.into_iter().filter_map(Result::err).collect();
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(wrong.join("\n")),
    }
}

/// Refuses [`left_out`] commits.
fn silent(dir: &Path, before: &str, head: &str, main: &str) -> Result<(), String> {
    let all = left_out(dir, before, head, main)?;
    if all.is_empty() {
        return Ok(());
    }
    let each: Vec<String> = all.iter().map(|c| format!("\n  {c}")).collect();
    Err(format!(
        "{} commit(s) of main's came with the merge and most of their text didn't (spec 036 FR14): bring it, or name each in a message of the branch's own, by ten digits of its hash, and say why:{}",
        all.len(),
        each.concat()
    ))
}

/// Refuses [`places`] without a reason.
fn undone(dir: &Path, before: &str, head: &str, main: &str) -> Result<(), String> {
    let all = places(dir, before, head, main)?;
    let list = git_out(dir, &["show", &format!("{head}:{LIST}")]).unwrap_or_default();
    let why = reasons(&list, before);
    let open: Vec<&Place> = all.iter().filter(|p| !why.contains_key(&p.id())).collect();
    let Some(first) = open.first() else {
        return Ok(());
    };
    Err(format!(
        "{} place(s) have main's text where the branch had its own, {}:{} (`{}`) the first (spec 036 FR14): put each back, or say why it is meant (`cargo xtask undone --write`)",
        open.len(),
        first.path,
        first.line,
        first.function
    ))
}

/// `cargo xtask undone`.
pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(args, &["before", "head", "main"])?;
    args.check(&["before", "head", "main", "write"])?;
    let dir = crate::util::repo_root();
    let branch = format!("origin/lean-{}", slean_base::lean_release::VERSION);
    let before = git_out(
        &dir,
        &["rev-parse", args.value("before").unwrap_or(&branch)],
    )?;
    let main = args.value("main").unwrap_or("origin/main");
    let head = args.value("head").unwrap_or("HEAD");
    let all = places(&dir, &before, head, main)?;
    let list = std::fs::read_to_string(dir.join(LIST)).unwrap_or_default();
    let why = reasons(&list, &before);
    let mut rows = format!("before\t{before}\n");
    for p in &all {
        let id = p.id();
        let reason = why.get(&id).map_or("?", String::as_str);
        rows.push_str(&format!("{}\t{}\t{id}\t{reason}\n", p.path, p.function));
        println!("== {}:{} {} [{id}] {reason}", p.path, p.line, p.function);
        // (a whole file may be gone, or be back that the branch had left out)
        let shown = |t: &str| t.lines().take(200).for_each(|l| println!("{l}"));
        println!("the branch had:");
        shown(&p.had);
        println!("it has main's:");
        shown(&p.has);
        println!();
    }
    if args.has("write") {
        let to = dir.join(LIST);
        std::fs::write(&to, rows).map_err(|e| format!("{}: {e}", to.display()))?;
    }
    let open = all.iter().filter(|p| !why.contains_key(&p.id())).count();
    let since = &before[..9];
    println!(
        "undone: {} places since {since}, {open} without a reason",
        all.len()
    );
    let left = left_out(&dir, &before, head, main)?;
    left.iter().for_each(|c| println!("left out: {c}"));
    println!(
        "left out: {} commit(s) of main's that nobody names",
        left.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{LIST, check, left_out, places, undone};
    use crate::commits::tests::{Repo, git};

    /// spec 036 FR14: a merge that takes main's side of a place where the branch had text of its own is
    /// refused until a line of the list says why; another merge's list counts for
    /// nothing. One that keeps the branch's text, or changes it to a third, is not (positive controls), nor is
    /// one that takes main's newer form of what the branch had from main, or a test's text.
    #[test]
    fn a_branch_keeps_its_own_through_a_merge() {
        let r = Repo::new("undone");
        let w = r.dir();
        let file = "ports/p/src/rule.rs";
        let text = |rule: &str, early: &str| {
            format!(
                "fn before() {{}}\n\nfn rule(x: u32) -> u32 {{\n    {rule}\n}}\n\nfn between() {{}}\n\nfn early() {{\n    {early}\n}}\n"
            )
        };
        let (main, own) = (
            "answer_of_mains_release(x)",
            "answer_of_this_release(x, false)",
        );
        r.commit(file, &text(main, "first_form();"), "the port");
        git(&w, &["push", "-q", "origin", "main", "main:lean-4.0.0"]);
        // The branch: its own rule, and what main has a moment later.
        git(&w, &["checkout", "-q", "-b", "version"]);
        r.commit(
            file,
            &text(own, "second_form_of_it();"),
            "this release's rule",
        );
        r.commit(
            "ports/p/tests/rule.rs",
            "fn test() { is(this_release()); }\n",
            "a test",
        );
        git(&w, &["push", "-q", "origin", "version:lean-4.0.0"]);
        let before = git(&w, &["rev-parse", "HEAD"]);
        git(&w, &["checkout", "-q", "main"]);
        r.commit(
            file,
            &text(main, "second_form_of_it();"),
            "main's second form",
        );
        let newer = "answer_of_mains_release(x, 1)";
        r.commit(
            file,
            &text(newer, "third_form_which_is_last();"),
            "main's rule and its third form",
        );
        r.commit(
            "ports/p/tests/rule.rs",
            "fn test() { is(mains_release()); }\n",
            "main's test",
        );
        git(&w, &["push", "-q", "origin", "main"]);
        git(&w, &["fetch", "-q", "origin"]);
        let merged = |rule: &str| {
            git(&w, &["checkout", "-q", "-B", "version", &before]);
            let _ = crate::git::out(&w, &["merge", "-q", "main"]);
            // (both have changed the test, too: here it has the version's)
            git(&w, &["checkout", "-q", "--ours", "ports/p/tests/rule.rs"]);
            r.commit(
                file,
                &text(rule, "third_form_which_is_last();"),
                "merge main",
            );
        };
        // (that `main`'s commit isn't there then is said by the other half, `a_commit_of_mains_that_a_merge_leaves_out_is_named`)
        let refused = || undone(&w, &before, "HEAD", "origin/main").err();
        merged(own);
        assert_eq!(refused(), None);
        merged("answer_of_this_release(x, true)");
        assert_eq!(refused(), None);
        merged(newer);
        let e = refused().unwrap();
        assert!(
            e.contains("1 place(s)") && e.contains("rule.rs:4 (`rule`)"),
            "{e}"
        );
        let e = crate::land::land(&w, "lean-4.0.0", &[], &[]).unwrap_err();
        assert!(
            e.contains("nothing pushed") && e.contains("spec 036 FR14"),
            "{e}"
        );
        let place = &places(&w, &before, "HEAD", "origin/main").unwrap()[0];
        assert_eq!((place.had.trim(), place.has.trim()), (own, newer));
        let row = |of: &str, why: &str| {
            let line = format!("{file}\trule\t{}\t{why}", place.id());
            r.commit(LIST, &format!("before\t{of}\n{line}\n"), "why");
        };
        row(&before, "?");
        assert!(refused().is_some());
        row("0123", "main's rule is this release's too");
        assert!(refused().is_some());
        row(&before, "main's rule is this release's too");
        assert_eq!(refused(), None);
        // (its other changes are on the branch, but for the test's, whose commit has to be named)
        let e = crate::land::land(&w, "lean-4.0.0", &[], &[]).unwrap_err();
        assert!(
            e.contains("main's test") && e.matches("rule.rs the most").count() == 1,
            "{e}"
        );
        let its = git(&w, &["log", "-1", "--format=%h", "--abbrev=10", "main"]);
        r.commit(
            "ports/p/README.md",
            "\n",
            &format!("without {its}: this release's test"),
        );
        crate::land::land(&w, "lean-4.0.0", &[], &[]).unwrap();
    }

    /// spec 036 FR14: a merge that keeps the branch's text in the place of a commit of `main`'s is refused until a message of the branch's own names that commit: one before the merge
    /// counts for nothing. One that has most of it isn't, wherever the text stands, nor what `main` has taken back since; and what came with an earlier merge isn't asked again.
    #[test]
    fn a_commit_of_mains_that_a_merge_leaves_out_is_named() {
        let r = Repo::new("undone-left-out");
        let w = r.dir();
        let file = "xtask/src/tool.rs";
        let lines = |of: &str, n: usize| -> String {
            (0..n)
                .map(|i| format!("    what_the_{of}_says(line_number, {i});\n"))
                .collect()
        };
        let text = |all: &[(&str, usize)]| {
            let body: String = all.iter().map(|(of, n)| lines(of, *n)).collect();
            format!("fn tool() {{\n{body}}}\n")
        };
        r.commit(file, &text(&[("first", 3)]), "a tool");
        git(&w, &["push", "-q", "origin", "main"]);
        git(&w, &["checkout", "-q", "-b", "version"]);
        r.commit(file, &text(&[("version", 9)]), "this release's");
        let before = git(&w, &["rev-parse", "HEAD"]);
        git(&w, &["checkout", "-q", "main"]);
        let on_main = |all: &[(&str, usize)], what: &str| {
            r.commit(file, &text(all), what);
            git(&w, &["rev-parse", "HEAD"])
        };
        on_main(&[("first", 3), ("short", 2)], "taken back below");
        let second = on_main(&[("first", 3), ("second", 6)], "the second form");
        git(&w, &["push", "-q", "origin", "main"]);
        git(&w, &["fetch", "-q", "origin"]);
        let merged = |own: &[(&str, usize)], message: &str| {
            git(&w, &["checkout", "-q", "-B", "version", &before]);
            let _ = crate::git::out(&w, &["merge", "-q", "main"]);
            r.commit(file, &text(own), message);
        };
        let left = |before: &str| -> Vec<String> {
            let all = left_out(&w, before, "HEAD", "origin/main").unwrap();
            all.into_iter().map(|c| c.commit).collect()
        };
        merged(&[("version", 9)], "Merge main");
        assert_eq!(left(&before), [second.as_str()]);
        let e = check(&w, &before, "HEAD", "origin/main").unwrap_err();
        let says = format!(
            "{} (6 of 6 lines, {file} the most): the second form",
            &second[..10]
        );
        assert!(
            e.contains("1 commit(s) of main's") && e.contains(&says),
            "{e}"
        );
        // (half of it, and it's there; less, and it isn't)
        merged(&[("version", 9), ("second", 3)], "Merge main");
        assert_eq!(left(&before), [""; 0]);
        merged(&[("version", 9), ("second", 2)], "Merge main");
        assert_eq!(left(&before), [second.as_str()]);
        merged(
            &[("version", 9)],
            &format!(
                "Merge main\n\nWithout {}: this release needs its own.",
                &second[..10]
            ),
        );
        assert_eq!(check(&w, &before, "HEAD", "origin/main"), Ok(()));
        // The next merge asks for what came since, whatever this one said.
        merged(&[("version", 9)], "Merge main");
        let earlier = git(&w, &["rev-parse", "HEAD"]);
        r.commit("xtask/src/other.rs", "fn other() {}\n", "goes on");
        assert_eq!(left(&earlier), [""; 0]);
    }

    /// spec 036 FR14: a loss is seen where the text still stands elsewhere, a short one too; so is a line or a file
    /// the branch had left out that is back; each of two alike has its own line in the list. A `#[cfg(test)]` further
    /// up hides nothing. What the merge moves elsewhere is there still.
    #[test]
    fn a_loss_is_seen_beside_its_like() {
        let r = Repo::new("undone-alike");
        let w = r.dir();
        let (file, gone) = ("ports/p/src/rules.rs", "ports/p/src/gone.rs");
        let (main, own) = ("a_rule_of_mains_release(x)", "a_rule_of_this_release(x, 1)");
        let text = |rules: [&str; 5], flag: &str, line: &str, last: &str| {
            let [a, b, c, d, e] = rules;
            format!(
                "#[cfg(test)]\nmod tests;\n\nfn a(x: u32) {{\n    {a};\n}}\n\nfn b(x: u32) {{\n    {b};\n}}\n\nfn twice(x: u32) {{\n    {c};\n    between();\n    {d};\n}}\n\nfn flag() {{\n    set(\n        {flag},\n    );\n}}\n\nfn line() {{\n    first();\n{line}    second();\n}}\n\n{last}fn moved(x: u32) {{\n    {e};\n}}\n"
            )
        };
        let line = "    a_step_of_mains_release();\n";
        r.commit(file, &text([main; 5], "false", line, ""), "the port");
        r.commit(gone, "fn of_mains_release_alone() {}\n", "one more file");
        let mains = "ports/p/tests/mains.rs";
        r.commit(mains, "fn once_mains() {}\n", "a test");
        let (shared, alike) = ("tests/lean/shared.lean", "tests/lean/alike.lean");
        let its = "#eval thisReleasesOwn\n";
        r.commit(shared, "#eval mains\n", "a shared test");
        r.commit(alike, its, "a test with the same contents");
        git(&w, &["rm", "-q", mains]);
        git(&w, &["commit", "-q", "-m", "main drops it"]);
        git(&w, &["push", "-q", "origin", "main"]);
        git(&w, &["checkout", "-q", "-b", "version"]);
        r.commit(file, &text([own; 5], "true", "", ""), "this release's");
        git(&w, &["rm", "-q", gone]);
        git(&w, &["commit", "-q", "-m", "this release has none of it"]);
        let own_test = "tests/lean/own.lean";
        r.commit(own_test, its, "a test of this release's");
        r.commit(shared, "#eval thisRelease\n", "this release's shared test");
        r.commit(mains, "fn once_mains() {}\n", "a test that main had once");
        let before = git(&w, &["rev-parse", "HEAD"]);
        git(&w, &["checkout", "-q", "main"]);
        r.commit("ports/p/src/other.rs", "fn other() {}\n", "main goes on");
        git(&w, &["push", "-q", "origin", "main"]);
        git(&w, &["fetch", "-q", "origin"]);
        let lost = |files: &[(&str, &str)]| -> Vec<(String, String)> {
            git(&w, &["checkout", "-q", "-B", "version", &before]);
            git(&w, &["merge", "-q", "-m", "merge main", "main"]);
            for (name, text) in files {
                r.commit(name, text, "merged");
            }
            let all = places(&w, &before, "HEAD", "origin/main").unwrap();
            all.iter().map(|p| (p.function.clone(), p.id())).collect()
        };
        let of = |files: &[(&str, &str)]| -> Vec<String> {
            lost(files).into_iter().map(|(f, _)| f).collect()
        };
        let with = |rules, flag, line| of(&[(file, &text(rules, flag, line, ""))]);
        assert_eq!(of(&[]), [""; 0]);
        let moved = format!("fn new_home(x: u32) {{\n    {own};\n}}\n\n");
        let moved = text([own, own, own, own, "new_home(x)"], "true", "", &moved);
        assert_eq!(of(&[(file, &moved)]), [""; 0]);
        assert_eq!(with([own, main, own, own, own], "true", ""), ["b"]);
        assert_eq!(with([own; 5], "false", ""), ["flag"]);
        assert_eq!(with([own; 5], "true", line), ["line"]);
        assert_eq!(of(&[(gone, "fn of_mains_release_alone() {}\n")]), ["-"]);
        // A file of its own gone, one changed from the base, one moved elsewhere, and one that main dropped
        // before. The first has the same contents as a file that stands elsewhere all along.
        let without = |file: &str, moved: Option<&str>| {
            of(&[]);
            git(&w, &["rm", "-q", file]);
            git(&w, &["commit", "-q", "-m", "merged"]);
            if let Some(to) = moved {
                r.commit(to, its, "moved");
            }
            let all = places(&w, &before, "HEAD", "origin/main").unwrap();
            all.into_iter().map(|p| p.path).collect::<Vec<_>>()
        };
        assert_eq!(without(own_test, None), [own_test]);
        assert_eq!(without(shared, None), [shared]);
        assert_eq!(without(own_test, Some("tests/lean/new/own.lean")), [""; 0]);
        assert_eq!(without(mains, None), [""; 0]);
        let both = lost(&[(file, &text([own, own, main, main, own], "true", "", ""))]);
        let [(a, one), (b, two)] = &both[..] else {
            panic!("{both:?}")
        };
        assert_eq!((a.as_str(), b.as_str()), ("twice", "twice"));
        assert_ne!(one, two);
    }
}
