//! spec 040 FR130: a limit that's raised says why. A check that's red because something takes longer is made right by a higher number in
//! `perf/`, too, and then nobody asks any more. `perf/raised.tsv` has a line for each number that went up: what it was, what it is, and
//! `Cause: …`, or `Owner: <who>, by <day>: …` as long as nobody knows it. `pre-push` and `land` refuse a commit that raises one without.

use std::collections::BTreeMap;
use std::path::Path;

const RAISED: &str = "perf/raised.tsv";

/// The files with a line `<of what> <tab> <item> <tab> <number>` for each limit, and those of one number, which are limits of `start`'s.
const LISTS: [&str; 2] = ["perf/instructions.tsv", "perf/op-bench.tsv"];
const START: [(&str, &str); 2] = [
    (crate::startup::GATE_BASELINE, "an empty file"),
    (crate::startup::IMPORT_GATE_BASELINE, "import Lean"),
];

type Item = (String, String);

/// A limit, as its file writes it. An error for what is none, such as `NaN`: whoever compares with it finds everything right.
fn limit(file: &str, number: &str) -> Result<f64, String> {
    let n: Option<f64> = number.parse().ok();
    n.filter(|n| n.is_finite() && *n > 0.0)
        .ok_or_else(|| format!("{file}: `{number}` is no limit"))
}

/// The limits, `read` giving a file of the tree (nothing for one that isn't there), and what's no limit there.
fn limits(read: impl Fn(&str) -> Option<String>) -> (BTreeMap<Item, f64>, Vec<String>) {
    let (mut all, mut wrong) = (BTreeMap::new(), Vec::new());
    let mut add = |of: &str, item: &str, n: Result<f64, String>| match n {
        Ok(n) => {
            all.insert((of.to_string(), item.to_string()), n);
        }
        Err(why) => wrong.push(why),
    };
    for file in LISTS {
        let text = read(file).unwrap_or_default();
        for l in text.lines().filter(|l| !l.starts_with('#')) {
            match l.split('\t').collect::<Vec<_>>()[..] {
                [of, item, number] => add(of, item, limit(file, number)),
                _ => add(
                    "",
                    "",
                    Err(format!("{file}: not `of<tab>item<tab>number`: {l}")),
                ),
            }
        }
    }
    for (file, item) in START {
        if let Some(text) = read(file) {
            let n = crate::startup::read_baseline(&text).filter(|n| *n > 0);
            let n = n.ok_or_else(|| format!("{file} begins with no limit"));
            add("start", item, n.map(|n| n as f64));
        }
    }
    (all, wrong)
}

/// Whether `now` is more than `was`, by more than two counts of the same differ: two hundredths by the machine; for Lean's tests and Mathlib's modules,
/// whose threads take one path or the other, what their check lets pass; a tenth for a time.
fn above(of: &str, was: f64, now: f64) -> bool {
    match of {
        "start" | crate::costs::PROGRAMS | crate::costs::OPERATIONS => now > was * 1.02,
        "lean-tests" | "mathlib-modules" => crate::costs::too_many(of, was, now),
        _ => now > was * 1.1,
    }
}

/// A line of [`RAISED`]: from what (nothing: there was no line), to what, and why.
type Raised<'a> = (Option<f64>, f64, &'a str);

const NO_LINE: &str = "no line";

fn raised(text: &str) -> Result<BTreeMap<Item, Raised<'_>>, String> {
    let line = |l| {
        let [of, item, from, to, why] = str::split(l, '\t').collect::<Vec<_>>()[..] else {
            return Err(format!(
                "{RAISED}: not `of<tab>item<tab>from<tab>to<tab>why`: {l}"
            ));
        };
        let from = match from {
            NO_LINE => None,
            from => Some(limit(RAISED, from)?),
        };
        Ok((
            (of.to_string(), item.to_string()),
            (from, limit(RAISED, to)?, why),
        ))
    };
    (text.lines().filter(|l| !l.starts_with('#')).map(line)).collect()
}

/// Whether `n` is the limit that a line of [`RAISED`] speaks of: that number, or one that two counts of the same may differ by.
fn is_that(of: &str, to: f64, n: f64) -> bool {
    !above(of, to, n) && !above(of, n, to)
}

/// Whether `why` is a cause, or says who looks for it and until when.
fn says_why(why: &str) -> bool {
    let after = |word| {
        why.strip_prefix(word)
            .map(str::trim)
            .filter(|w| !w.is_empty())
    };
    let by = |w: &str| {
        w.split_once(", by ")
            .is_some_and(|(who, day)| !who.is_empty() && day.contains(|c: char| c.is_ascii_digit()))
    };
    after("Cause: ").is_some() || after("Owner: ").is_some_and(by)
}

/// The limits of a commit, and its list of those that were raised.
struct Tree {
    limits: BTreeMap<Item, f64>,
    no_limits: Vec<String>,
    list: String,
}

impl Tree {
    fn of(dir: &Path, rev: &str) -> Result<Tree, String> {
        let there = crate::git::out(dir, &["ls-tree", "--name-only", rev, "--", "perf/"])?;
        let mut texts = BTreeMap::new();
        for file in (LISTS.into_iter().chain(START.map(|s| s.0))).chain([RAISED]) {
            if there.lines().any(|f| f == file) {
                texts.insert(
                    file,
                    crate::git::out(dir, &["show", &format!("{rev}:{file}")])?,
                );
            }
        }
        let (limits, no_limits) = limits(|file| texts.get(file).cloned());
        Ok(Tree {
            limits,
            no_limits,
            list: texts.remove(RAISED).unwrap_or_default(),
        })
    }
}

/// What's wrong with the limits from one commit to a later one: what's no limit; one that's raised without a line in the list that says why, from
/// where it was before it went up, in this commit or before it; and one that a check can't do without and that's gone: the start's two, and all of a
/// kind. (A line that's gone from a list is one of an item that has become short; one that's new is raised, too, where others of its kind had a line
/// before: the check asked for it.)
fn wrong(was: &Tree, now: &Tree) -> Result<Vec<String>, String> {
    let (before, raised) = (raised(&was.list)?, raised(&now.list)?);
    let mut all = now.no_limits.clone();
    for (item, &n) in &now.limits {
        let (of, name) = item;
        let from = was.limits.get(item).copied();
        // (where it was before it went up at all, as the list had it)
        let first = match (from, before.get(item)) {
            (_, Some((None, ..))) => None,
            (w, Some((Some(first), ..))) => Some(w.map_or(*first, |w| w.min(*first))),
            (w, None) => w,
        };
        let is_raised = match first {
            Some(first) => above(of, first, n),
            None => was.limits.keys().any(|(o, _)| o == of),
        };
        if !is_raised {
            continue;
        }
        let is_first = |from: Option<f64>| match (from, first) {
            (None, first) => first.is_none(),
            (Some(from), Some(first)) => !above(of, first, from),
            (Some(_), None) => true,
        };
        let said = raised.get(item);
        if !said.is_some_and(|&(f, to, why)| is_first(f) && says_why(why) && is_that(of, to, n)) {
            let from = from.map_or(NO_LINE.into(), |w| w.to_string());
            let first = first.map_or(NO_LINE.into(), |w| w.to_string());
            all.push(format!("{of} {name}: {from} to {n} (at first {first})"));
        }
    }
    for (of, name) in was.limits.keys() {
        let kind = |(o, n): &Item| o == of && (of != "start" || n == name);
        if !now.limits.keys().any(kind) {
            all.push(format!("{of} {name}: its limit is gone"));
        }
    }
    Ok(all)
}

/// What is wrong when one of the commits `base..tip` raises a limit and has no cause for it, or leaves one that is none ([`wrong`]). Each commit is
/// looked at by itself, so that what one takes out another doesn't put in again without a word, and then what they come to.
pub(crate) fn raised_without_a_word(dir: &Path, base: &str, tip: &str) -> Option<String> {
    let wrong = match of_commits(dir, base, tip) {
        Ok(wrong) if wrong.is_empty() => return None,
        Ok(wrong) => wrong.join("; "),
        Err(why) => why,
    };
    Some(format!(
        "a limit is raised, or gone, and has no line in {RAISED} with what it was before it went up, what it is now, and its `Cause: …`, or `Owner: <who>, by <day>: …` as long as nobody knows it (spec 040 FR130): {wrong}"
    ))
}

fn of_commits(dir: &Path, base: &str, tip: &str) -> Result<Vec<String>, String> {
    let range = format!("{base}..{tip}");
    let args = [
        "rev-list",
        "--reverse",
        "--topo-order",
        &range,
        "--",
        "perf",
    ];
    let commits = crate::git::out(dir, &args)?;
    let commits: Vec<&str> = commits.split_whitespace().collect();
    let mut all = Vec::new();
    for commit in &commits {
        let was = Tree::of(dir, &format!("{commit}^"))?;
        let these = wrong(&was, &Tree::of(dir, commit)?)?;
        all.extend(these.iter().map(|w| format!("{}: {w}", &commit[..10])));
    }
    if all.is_empty() && commits.len() > 1 {
        all = wrong(&Tree::of(dir, base)?, &Tree::of(dir, tip)?)?;
    }
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A repository of its own with the files of `perf/`, a commit after the other.
    struct Repo(std::path::PathBuf);

    impl Repo {
        fn new(name: &str) -> Repo {
            let name = format!("slean-limits-{name}-{}", std::process::id());
            let repo = Repo(std::env::temp_dir().join(name));
            let _ = std::fs::remove_dir_all(&repo.0);
            std::fs::create_dir_all(repo.0.join("perf")).unwrap();
            repo.git(&["init", "-q", "."]);
            repo.git(&["commit", "-q", "--allow-empty", "-m", "first"]);
            repo
        }

        fn git(&self, args: &[&str]) {
            let who = ["-c", "user.name=t", "-c", "user.email=t@example.com"];
            crate::git::out(&self.0, &[&who[..], args].concat()).unwrap();
        }

        /// What's said of a commit with these files (one of no text is taken out).
        fn commit(&self, files: &[(&str, &str)]) -> Option<String> {
            for (file, text) in files {
                let at = self.0.join("perf").join(file);
                match text.is_empty() {
                    true => std::fs::remove_file(at).unwrap(),
                    false => std::fs::write(at, text).unwrap(),
                }
            }
            self.git(&["add", "-A"]);
            self.git(&["commit", "-q", "-m", "numbers"]);
            self.last(1)
        }

        /// What's said of the last `n` commits together.
        fn last(&self, n: usize) -> Option<String> {
            raised_without_a_word(&self.0, &format!("HEAD~{n}"), "HEAD")
        }
    }

    impl Drop for Repo {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn list(omega: &str, more: &str) -> String {
        format!("# a list\nlean-bench\tcore/omega\t{omega}\nlean-tests\ta.lean\t30.0\n{more}")
    }

    fn raised_list(item: &str, from: &str, to: &str, why: &str) -> String {
        format!("# what was raised\n{item}\t{from}\t{to}\t{why}\n")
    }

    const OMEGA: &str = "lean-bench\tcore/omega";
    const NUMBERS: &str = "instructions.tsv";

    /// spec 040 FR130: a commit that raises a limit, or gives one to an item that the check asked a line for, says its cause, or who looks for it
    /// until when, and the number that it's raised to; one that lowers a limit to where it was, or raises it by what two counts differ, needs no word. As
    /// long as it's higher, the list says so.
    #[test]
    fn a_raised_limit_says_why() {
        let repo = Repo::new("why");
        let numbers = |omega: &str, more: &str| repo.commit(&[(NUMBERS, &list(omega, more))]);
        // the first list: nothing is raised
        assert_eq!(numbers("20.9", ""), None);
        assert_eq!(numbers("21.2", ""), None, "by two hundredths and less");
        let said = numbers("23.9", "").unwrap();
        assert!(said.contains("core/omega: 21.2 to 23.9"), "{said}");
        // lowered again: no word. Then with one that says nothing, another number, and enough
        assert_eq!(numbers("20", ""), None);
        let mut omega = 20;
        for (more, why, right) in [
            ("", "", false),
            ("", "Cause: ", false),
            ("", "Owner: somebody", false),
            ("", "Owner: somebody, by and by", false),
            ("0", "Cause: a repair", false),
            ("", "Owner: somebody, by Dec 28: it came with 1.13.0", true),
            (".1", "Cause: 1234567 asks twice", true),
        ] {
            omega += 3;
            let raised = raised_list(OMEGA, "20", &format!("{omega}{more}"), why);
            let list = list(&omega.to_string(), "");
            let said = repo.commit(&[("raised.tsv", &raised), (NUMBERS, &list)]);
            assert_eq!(said.is_none(), right, "{omega}{more} {why}: {said:?}");
        }
        // the same line doesn't do for the next rise, nor one that says it was more than it was, or nothing
        assert!(numbers("50", "").is_some());
        repo.git(&["reset", "-q", "--hard", "HEAD~1"]);
        for (from, right) in [("41", false), ("38", false), (NO_LINE, false), ("20", true)] {
            let raised = raised_list(OMEGA, from, "50", "Cause: a repair");
            let files = [("raised.tsv", &*raised), (NUMBERS, &list("50", ""))];
            assert_eq!(repo.commit(&files).is_none(), right, "from {from}");
            if !right {
                repo.git(&["reset", "-q", "--hard", "HEAD~1"]);
            }
        }
        // (its line stays as long as the limit is above where it was, and says how high it is)
        let none = "# what was raised\n";
        for (list_of_raised, omega, right) in [
            (none, "50", false),
            (none, "30", false),
            (
                &raised_list(OMEGA, "20", "50", "Cause: a repair"),
                "30",
                false,
            ),
            (
                &raised_list(OMEGA, "30", "50", "Cause: a repair"),
                "50",
                false,
            ),
            (
                &raised_list(OMEGA, "20", "30", "Cause: half a repair"),
                "30",
                true,
            ),
            (none, "20.3", true),
        ] {
            let files = [("raised.tsv", list_of_raised), (NUMBERS, &list(omega, ""))];
            assert_eq!(
                repo.commit(&files).is_none(),
                right,
                "{omega} {list_of_raised}"
            );
            if !right {
                repo.git(&["reset", "-q", "--hard", "HEAD~1"]);
            }
        }
        // a line for an item that had none, among others of its kind, without a word and with one; the first of a kind
        let more = "lean-tests\tnew.lean\t40.0\n";
        let said = numbers("20", more).unwrap();
        assert!(said.contains("new.lean: no line to 40"), "{said}");
        assert_eq!(numbers("20", ""), None);
        let raised = raised_list("lean-tests\tnew.lean", NO_LINE, "40.0", "Cause: it's new");
        let files = [("raised.tsv", &*raised), (NUMBERS, &list("20", more))];
        assert_eq!(repo.commit(&files), None);
        let first = format!("{more}mathlib-modules\tM\t70.0\n");
        assert_eq!(numbers("20", &first), None);
        // the start's own files
        let start = |n: u64| repo.commit(&[("startup-gate.txt", &format!("{n} instructions\n"))]);
        assert_eq!(start(564_441_542), None);
        let said = start(6_667_492_995).unwrap();
        assert!(said.contains("start an empty file"), "{said}");
        assert_eq!(start(2_000_000_000), None);
    }

    /// spec 040 FR130: there's no way around it (adversarial-tests, Dec 26): a number that nobody can compare with, in a limit or in the line that says
    /// why; the start's limit taken out, and put in again as another; one commit that takes out and the next that puts in. And commits that are
    /// right each by itself are right together; what was no limit can be repaired.
    #[test]
    fn a_limit_is_a_number_and_stays() {
        let repo = Repo::new("way-around");
        let start = "564441542 instructions\n";
        let files = [
            ("startup-gate.txt", start),
            ("import-gate.txt", "920337145 of them\n"),
        ];
        assert_eq!(repo.commit(&files), None);
        assert_eq!(repo.commit(&[(NUMBERS, &list("20", ""))]), None);
        for n in ["NaN", "inf", "-1", "0", "", "20 G"] {
            assert!(repo.commit(&[(NUMBERS, &list(n, ""))]).is_some(), "{n}");
            // (a number again by the next commit, but a higher one: the two are refused together)
            repo.commit(&[(NUMBERS, &list("26", ""))]);
            assert!(repo.last(2).is_some(), "{n}");
            repo.git(&["reset", "-q", "--hard", "HEAD~2"]);
        }
        for to in ["inf", "NaN", "500", "23"] {
            let raised = raised_list(OMEGA, "20", to, "Cause: a repair");
            let files = [("raised.tsv", &*raised), (NUMBERS, &list("22", ""))];
            assert!(repo.commit(&files).is_some(), "{to}");
            repo.git(&["reset", "-q", "--hard", "HEAD~1"]);
        }
        for text in ["6.7 G instructions\n", "", "-3\n"] {
            assert!(
                repo.commit(&[("startup-gate.txt", text)]).is_some(),
                "{text}"
            );
            // (put in again: by itself, and both together)
            let again = repo.commit(&[("startup-gate.txt", "9000000000 instructions\n")]);
            assert!(again.is_some() && repo.last(2).is_some(), "{text}");
            repo.git(&["reset", "-q", "--hard", "HEAD~2"]);
        }
        let both = [("startup-gate.txt", ""), ("import-gate.txt", "")];
        assert!(repo.commit(&both).is_some());
        let files = [
            ("startup-gate.txt", "9000000000\n"),
            ("import-gate.txt", "20000000000\n"),
        ];
        repo.commit(&files);
        assert!(repo.last(2).is_some());
        repo.git(&["reset", "-q", "--hard", "HEAD~2"]);
        // an item's line taken out, and put in again
        let none = "# a list\nlean-tests\ta.lean\t30.0\nlean-bench\tcore/simp\t30\n";
        let other = |omega: &str| format!("{none}{OMEGA}\t{omega}\n");
        assert!(repo.commit(&[(NUMBERS, &other("20"))]).is_some());
        assert_eq!(repo.commit(&[(NUMBERS, none)]), None);
        assert!(repo.commit(&[(NUMBERS, &other("24"))]).is_some());
        // two rises, each with its word: the second line says where the first one began
        for to in ["30", "36"] {
            let raised = raised_list(OMEGA, "24", to, "Cause: a repair");
            let files = [("raised.tsv", &*raised), (NUMBERS, &other(to))];
            assert_eq!(repo.commit(&files), None);
        }
        assert_eq!(repo.last(2), None);
        // a list that's gone, and all of a kind
        assert!(repo.commit(&[(NUMBERS, "")]).is_some());
        repo.git(&["reset", "-q", "--hard", "HEAD~1"]);
        let one_kind = "lean-tests\ta.lean\t30.0\n";
        assert!(repo.commit(&[(NUMBERS, one_kind)]).is_some());
    }

    /// spec 040 FR130: each line of the list there is says why, and it's of a limit that's as high as it says, above what it was: one that came down has no
    /// line.
    #[test]
    fn what_was_raised_is_raised_still() {
        let read = |file: &str| std::fs::read_to_string(crate::util::repo_root().join(file)).ok();
        let (list, (limits, wrong)) = (read(RAISED).unwrap(), limits(read));
        assert!(limits.len() > 100 && wrong.is_empty(), "{wrong:?}");
        for ((of, item), (from, to, why)) in raised(&list).unwrap() {
            assert!(says_why(why), "{of} {item}: {why}");
            let now = limits[&(of.clone(), item.clone())];
            let holds = from.is_none_or(|from| above(&of, from, now)) && is_that(&of, to, now);
            assert!(
                holds,
                "{of} {item} is {now}: its line in {RAISED} is of another number"
            );
        }
    }
}
