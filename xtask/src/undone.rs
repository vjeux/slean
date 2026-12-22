//! `cargo xtask undone` (spec 036 FR14): what a merge of `main` took from a version branch.
//!
//! A version branch has text of its own where its Lean release differs from `main`'s. A merge that takes
//! `main`'s side of such a place gives the branch another release's rule, and nothing says so (Dec 19: the merge
//! for 1.7.0 undid eight rules of v4.37.0 that way, three of them found from outside: GitHub #33, #39,
//! #40). [`push_branch`](crate::internal_names::push_branch) pushes no branch with such a place, unless [`LIST`]
//! says why it is meant.
//!
//! A branch's own text is what it had beside its merge base with `main`, where `main`'s file never had it: what
//! came early from `main` is not. It is undone where `main`'s file has, or had, what now stands in its place.
//! Texts are compared without white space and comment lines. Two kinds are left out, since other checks find
//! them: tests, which ask the branch's own stock Lean, and the names of exports (`abi-verify`, `byname-check`).

use crate::push::git_out;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;
use std::path::Path;

pub const USAGE: &str = "  undone [--before REV] [--head REV] [--main REV] [--write]
      The places where a version branch (HEAD) has main's text in place of its own since --before (default:
      origin's branch of this tree's Lean release), as after a merge of main (origin's). --write lists them, for
      a reason each, in specs/036-multi-version-compat/merged-away.tsv. `push-branch` asks this first (spec
      036 FR14).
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

/// A place where the branch had text of its own, and has `main`'s.
#[derive(Debug)]
struct Place {
    path: String,
    function: String,
    /// The line it stood at, from 1.
    line: usize,
    had: String,
    has: String,
}

impl Place {
    /// Names it in [`LIST`]: by its texts, so that a line cannot excuse another change there.
    fn id(&self) -> String {
        let bare = |t: &str| bare(&t.lines().collect::<Vec<_>>());
        let text = format!("{}\0{}\0{}", self.path, bare(&self.had), bare(&self.has));
        let digest = Sha256::digest(text.as_bytes());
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

    fn is_in(&self, text: &str) -> bool {
        text.contains(&self.between) || self.alone.as_ref().is_some_and(|t| text.contains(t))
    }
}

/// The lines of `a`'s and `b`'s files that `git diff` gives for each other, by path.
fn hunks(dir: &Path, a: &str, b: &str) -> Result<BTreeMap<String, Vec<[Range<usize>; 2]>>, String> {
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

/// Whether another check would find that the branch lost this: a test, or an export's attribute alone.
fn found_elsewhere(path: &str, lines: &[&str], own: &Range<usize>) -> bool {
    let test = |l: &&str| l.starts_with("#[cfg(test)]") || l.starts_with("#[cfg(all(test");
    let attribute = |l: &str| {
        let l = l.trim();
        let words = ["#[", ")]", "\"", "boxed", "erased", "red_arg", "repr", "//"];
        l.is_empty() || words.iter().any(|w| l.starts_with(w))
    };
    path.contains("/tests/")
        || lines[..own.start].iter().any(test)
        || !own.is_empty() && lines[own.clone()].iter().all(|l| attribute(l))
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

/// The places where the branch at `before` had text of its own, and `head` has `main`'s: what it had beside
/// `base`, looked for in `main`, is there without a difference in `head`, or as `main` had it once.
fn places(dir: &Path, before: &str, head: &str, main: &str) -> Result<Vec<Place>, String> {
    let base = git_out(dir, &["merge-base", before, main])?;
    let merged = git_out(dir, &["merge-base", head, main])?;
    let (was, had) = (files(dir, &base)?, files(dir, before)?);
    let (has, theirs) = (files(dir, head)?, files(dir, &merged)?);
    let (moved, kept) = (hunks(dir, &base, &merged)?, hunks(dir, &merged, head)?);
    let one = |t: &String| bare(&t.lines().collect::<Vec<_>>());
    let now: HashMap<&String, String> = has.iter().map(|(p, t)| (p, one(t))).collect();
    let none = Vec::new();
    let mut found = Vec::new();
    for (path, own) in hunks(dir, &base, before)? {
        let [old, mine, theirs, new] = [&was, &had, &theirs, &has].map(|f| lines(f, &path));
        let here = now.get(&path).map_or("", String::as_str);
        for [base, own] in own {
            if bare(&mine[own.clone()]) == bare(&old[base.clone()])
                || found_elsewhere(&path, &mine, &own)
            {
                continue;
            }
            let text = Wanted::new(&mine, &own);
            // (there still, or in another file)
            let elsewhere = |t: &String| now.values().any(|f| f.contains(t));
            if text.is_in(here) || text.alone.as_ref().is_some_and(elsewhere) {
                continue;
            }
            let at = through(moved.get(&path).unwrap_or(&none), &base);
            let differs = kept.get(&path).unwrap_or(&none).iter();
            let differs: Vec<_> = differs.filter(|[r, _]| meets(r, &at)).collect();
            let there = match &differs[..] {
                [] => None,
                [[_, first], ..] => {
                    let there = first.start..differs[differs.len() - 1][1].end;
                    if bare(&new[there.clone()]).is_empty() {
                        continue; // left out, unlike `main`
                    }
                    Some(there)
                }
            };
            let shown = there
                .as_ref()
                .map_or(&theirs[at], |r| &new[r.clone()])
                .join("\n");
            found.push((
                text,
                there.map(|r| Wanted::new(&new, &r)),
                Place {
                    path: path.clone(),
                    function: function(&mine, own.start),
                    line: own.start + 1,
                    had: mine[own].join("\n"),
                    has: shown,
                },
            ));
        }
    }
    let paths = found.iter().map(|(_, _, p)| p.path.as_str()).collect();
    let mains = ever(dir, main, &paths)?;
    let in_main = |path: &str, t: &Wanted| {
        let all = mains.get(path);
        all.is_some_and(|all| all.iter().any(|f| t.is_in(f)))
    };
    found.retain(|(own, there, p)| {
        !in_main(&p.path, own) && there.as_ref().is_none_or(|t| in_main(&p.path, t))
    });
    Ok(found.into_iter().map(|(_, _, p)| p).collect())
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

/// Refuses `head`, the branch that was at `before`, when it has a place without a reason.
pub(crate) fn check(dir: &Path, before: &str, head: &str, main: &str) -> Result<(), String> {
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
    let all = places(&dir, &before, args.value("head").unwrap_or("HEAD"), main)?;
    let list = std::fs::read_to_string(dir.join(LIST)).unwrap_or_default();
    let why = reasons(&list, &before);
    let mut rows = format!("before\t{before}\n");
    for p in &all {
        let id = p.id();
        let reason = why.get(&id).map_or("?", String::as_str);
        rows.push_str(&format!("{}\t{}\t{id}\t{reason}\n", p.path, p.function));
        println!("== {}:{} {} [{id}] {reason}", p.path, p.line, p.function);
        println!("the branch had:\n{}\nit has main's:\n{}\n", p.had, p.has);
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
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{LIST, check, places};
    use crate::internal_names::tests::{Repo, git};

    /// spec 036 FR14: a merge that takes main's side of a place where the branch had text of its own is
    /// refused, by `push-branch` too, until a line of the list says why; another merge's list counts for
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
            let _ = crate::push::git_out(&w, &["merge", "-q", "main"]);
            r.commit(
                file,
                &text(rule, "third_form_which_is_last();"),
                "merge main",
            );
        };
        let refused = || check(&w, &before, "HEAD", "origin/main").err();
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
        let e = crate::internal_names::push_branch_of(&w, "lean-4.0.0").unwrap_err();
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
        crate::internal_names::push_branch_of(&w, "lean-4.0.0").unwrap();
    }
}
