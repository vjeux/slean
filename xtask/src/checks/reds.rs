//! spec 004 FR93: what random numbers have found since the last release, on whatever commit, has to be right in the next one: with the same
//! numbers, on that release's programs, and with the very case compared that was wrong. Where no run can do that, somebody has looked at it, and
//! a list says so.
//!
//! (Dec 26, 2026: 1.23.0 was public when this was asked for the first time, by hand. Fifteen numbers had been wrong on `main` that day, and nobody
//! had asked them again of what was released: only the records of the release's own commit had been looked at. Twelve were right then, two weren't,
//! and in three runs that were right the very case had been left out.)

use super::{Found, Record};
use slean_oracle::asked::is_part;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// What somebody has looked at by hand.
const BY_HAND: &str = include_str!("../../data/answered-by-hand.txt");

/// Refuses unless the list in this program can be read and is the one that `commit` has: a landing and a release take for answered what it answers.
pub(crate) fn has_the_list_of(root: &Path, commit: &str) -> Result<(), String> {
    by_hand(BY_HAND)?;
    let at = format!("{commit}:xtask/data/answered-by-hand.txt");
    match crate::git::out(root, &["show", &at])?.trim() == BY_HAND.trim() {
        true => Ok(()),
        false => Err(format!(
            "this xtask was built with another list than {at}: build it there"
        )),
    }
}

/// A line of [`BY_HAND`].
#[derive(Debug, PartialEq)]
struct ByHand<'a> {
    lean: &'a str,
    seed: u64,
    /// The first words of the check's line in the table, whole: several checks ask one number, and name their cases alike (`plan 20`).
    check: &'a str,
    /// As the run called it, or `-` for what it had no name for.
    case: &'a str,
}

fn by_hand(text: &str) -> Result<Vec<ByHand<'_>>, String> {
    let lines = text
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'));
    lines.map(ByHand::of).collect()
}

impl<'a> ByHand<'a> {
    fn of(line: &'a str) -> Result<ByHand<'a>, String> {
        let bad = || format!("answered-by-hand.txt: not `LEAN NUMBER [CHECK] CASE  # why`: {line}");
        let (what, why) = line.split_once("  # ").ok_or_else(bad)?;
        let (lean, what) = what.split_once(' ').ok_or_else(bad)?;
        let (seed, what) = what.split_once(" [").ok_or_else(bad)?;
        let (check, case) = what.split_once("] ").ok_or_else(bad)?;
        let seed = seed.parse().map_err(|_| bad())?;
        let words = [check, case, why];
        match words.iter().any(|w| w.trim().is_empty()) {
            true => Err(bad()),
            false => Ok(ByHand {
                lean,
                seed,
                check,
                case,
            }),
        }
    }

    /// Whether it's of the check whose line in the table is `row`.
    fn is_of(&self, row: &str) -> bool {
        let rest = row.strip_prefix(self.check);
        rest.is_some_and(|r| r.is_empty() || r.starts_with(' '))
    }
}

/// This release's version and the one whose answers it has ([`lean_release::ANSWERS_AS`]): the same sources, so what somebody has looked at on one of
/// them is looked at on both.
///
/// [`lean_release::ANSWERS_AS`]: slean_base::lean_release::ANSWERS_AS
const TWINS: [&str; 2] = [
    slean_base::lean_release::VERSION,
    slean_base::lean_release::ANSWERS_AS,
];

/// What `by_hand` doesn't answer of what `found` says the check `row` was wrong in with its random numbers on Lean `lean`: the cases, and whether there's something
/// beside them that has no name. A line of one of `twins` stands for the other, too.
fn left<'f>(
    by_hand: &[ByHand],
    twins: [&str; 2],
    lean: &str,
    (row, found): (&str, &'f Found),
) -> (Vec<&'f String>, bool) {
    let is_of = |line: &str| line == lean || twins.contains(&line) && twins.contains(&lean);
    let its: Vec<&ByHand> = (by_hand.iter())
        .filter(|l| is_of(l.lean) && Some(l.seed) == found.seed && l.is_of(row))
        .collect();
    let is_by_hand = |case: &str| its.iter().any(|l| is_part(l.case, case));
    let (mut wrong, has_no_name) = found.wrong();
    wrong.retain(|case| !is_by_hand(case));
    (wrong, has_no_name && !is_by_hand("-"))
}

/// Whether [`BY_HAND`] answers all that `found` says the check `row` was wrong in with its random numbers.
pub(super) fn is_by_hand(row: &str, found: &Found) -> bool {
    let lean = slean_base::lean_release::VERSION;
    let of = (row, found);
    by_hand(BY_HAND).is_ok_and(|lines| left(&lines, TWINS, lean, of) == (vec![], false))
}

/// The first case of [`BY_HAND`] that has a name, of this version of Lean: its number, its check, and that name.
#[cfg(test)]
pub(super) fn one_by_hand() -> Option<(u64, &'static str, &'static str)> {
    let mut lines = by_hand(BY_HAND).unwrap().into_iter();
    let line = lines.find(|l| l.lean == slean_base::lean_release::VERSION && l.case != "-")?;
    Some((line.seed, line.check, line.case))
}

/// The records in the directories `dirs`. (One that nobody can read may be the one that says it.)
fn records(dirs: &[PathBuf]) -> Result<Vec<Record>, String> {
    let mut records = vec![];
    for dir in dirs {
        let failed = |e: std::io::Error| format!("{}: {e}", dir.display());
        for entry in std::fs::read_dir(dir).map_err(failed)? {
            let file = entry.map_err(failed)?.path();
            if file.extension().is_none_or(|e| e != "json") {
                continue;
            }
            let text = std::fs::read(&file).map_err(failed)?;
            let record = serde_json::from_slice(&text);
            records.push(record.map_err(|e| format!("{}: no record: {e}", file.display()))?);
        }
    }
    Ok(records)
}

/// A run of a check that goes by random numbers.
#[derive(Clone, Copy)]
struct Run<'a> {
    of: &'a Record,
    row: &'a str,
    seed: u64,
    found: &'a Found,
}

impl<'a> Run<'a> {
    fn all(records: &'a [Record]) -> impl Iterator<Item = Run<'a>> {
        let of = |of: &'a Record| {
            let run = move |(row, found): (&'a String, &'a Found)| {
                let seed = found.seed?;
                Some(Run {
                    of,
                    row,
                    seed,
                    found,
                })
            };
            of.every().filter_map(run)
        };
        records.iter().flat_map(of)
    }

    fn asked(&self) -> Option<&'a str> {
        let cases = self.found.cases.as_ref()?;
        Some(cases.asked.as_str()).filter(|asked| !asked.is_empty())
    }

    /// Whether this one asked what `other` did: by what each says that it asked, or else by the numbers.
    fn is_same(&self, other: &Run) -> bool {
        match (self.asked(), other.asked()) {
            (Some(a), Some(b)) => a == b,
            _ => (self.row, self.seed) == (other.row, other.seed),
        }
    }

    /// Why nothing answers this run, one that was wrong: neither one of `right`, those that were right on the release's programs, nor a line of
    /// `by_hand`.
    fn lacks(&self, right: &[Run], by_hand: &[ByHand]) -> Option<String> {
        let (left, has_no_name) = left(by_hand, TWINS, &self.of.lean, (self.row, self.found));
        if left.is_empty() && !has_no_name {
            return None;
        }
        let mut why = "no run with them was right on the release's programs, on a published commit"
            .to_string();
        for run in right {
            // (a build that isn't a release's says nothing of what was found with one that is)
            if run.of.landing && !self.of.landing {
                continue;
            }
            if !run.is_same(self) {
                if (run.row, run.seed) == (self.row, self.seed) {
                    why = "the check asks something else with them by now".into();
                }
                continue;
            }
            match run.found.leaves_out(self.found, &left, has_no_name) {
                None => return None,
                Some(left_out) => why = left_out,
            }
        }
        Some(why)
    }
}

/// What random numbers found since the last release.
pub(super) struct Reds {
    /// The releases before, by their tags.
    since: Vec<String>,
    /// How many numbers found something, each a check's own.
    found: usize,
    /// Those that nothing answers, a line each.
    pub(super) open: Vec<String>,
}

impl std::fmt::Display for Reds {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let since = match self.since.last() {
            Some(tag) => format!("since {tag}"),
            None => "(there's no tag of a release before)".into(),
        };
        let (n, open) = (self.found, self.open.len());
        write!(
            f,
            "{n} random number(s) found something {since}, {open} of them without an answer"
        )?;
        self.open
            .iter()
            .try_for_each(|line| write!(f, "\n  {line}"))
    }
}

/// Of the records in `dirs`: what random numbers found of the versions `leans` since the releases before `commits`, and whether it's answered on
/// their programs.
pub(super) fn of(
    root: &Path,
    commits: &[&str],
    leans: &[&str],
    dirs: &[PathBuf],
) -> Result<Reds, String> {
    let records = records(dirs)?;
    let before = Before::of(root, commits, leans)?;
    let counts = |run: &Run| {
        !run.found.right && leans.contains(&&*run.of.lean) && !before.has(&run.of.commit, run.seed)
    };
    let mut found: BTreeMap<(u64, &str), Vec<Run>> = BTreeMap::new();
    for run in Run::all(&records).filter(counts) {
        found.entry((run.seed, run.row)).or_default().push(run);
    }
    // (few of all runs, and so few questions to Git)
    let is_asked = |run: &Run| {
        found
            .values()
            .flatten()
            .any(|red| run.is_same(red) || run.seed == red.seed)
    };
    let mut its = BTreeMap::new();
    let mut is_its = |record: &Record| {
        let is = || {
            let of = |release: &&str| super::has_programs_of(root, release, record);
            commits.iter().any(of)
        };
        *its.entry(record.commit.clone()).or_insert_with(is)
    };
    let right = Run::all(&records).filter(|run| run.found.right && is_asked(run));
    let right: Vec<Run> = right.filter(|run| is_its(run.of)).collect();
    let by_hand = by_hand(BY_HAND)?;
    let open = found.iter().filter_map(|((seed, row), reds)| {
        let lacks = |red: &Run| red.lacks(&right, &by_hand);
        let (red, why) = reds.iter().find_map(|red| Some((red, lacks(red)?)))?;
        let (of, red) = (red.of, red.found);
        let said: String = red.said.replace('\n', " ").chars().take(160).collect();
        let commit = &of.commit[..of.commit.len().min(12)];
        Some(format!(
            "`{row}` with {seed}: wrong on {commit} ({said}), and {why}"
        ))
    });
    Ok(Reds {
        since: before.tags,
        found: found.len(),
        open: open.collect(),
    })
}

/// The releases of some versions of Lean that lie below a commit.
#[derive(Default)]
struct Before {
    /// Their tags, the last one last.
    tags: Vec<String>,
    /// All commits that they had.
    commits: BTreeSet<String>,
    /// All commits that there are here. (Asked at once: a clone without all files would ask GitHub for each that it hasn't got.)
    known: BTreeSet<String>,
    /// When the last one's commit was made, in microseconds since 1970: a number that no run had before is the time when it was drawn.
    last: u64,
}

impl Before {
    fn of(root: &Path, commits: &[&str], leans: &[&str]) -> Result<Before, String> {
        let git = |args: &[&str]| crate::git::out(root, args);
        let mut tags = BTreeSet::new();
        for (commit, lean) in commits
            .iter()
            .flat_map(|c| leans.iter().map(move |l| (c, l)))
        {
            let of = format!("refs/tags/v{lean}-slean.*");
            let format =
                "--format=%(objectname) %(*objectname) %(creatordate:unix) %(refname:short)";
            let there = git(&["for-each-ref", &format!("--merged={commit}"), format, &of])?;
            for line in there.lines() {
                // (an annotated tag has its commit behind its own name, another one an empty word; the release's own may be there already)
                let [own, of, made, tag] = line.split(' ').collect::<Vec<_>>()[..] else {
                    return Err(format!("git for-each-ref: {line}"));
                };
                if ![own, of].contains(commit) {
                    let made: u64 = made.parse().map_err(|e| format!("{line}: {e}"))?;
                    tags.insert((made, tag.to_string()));
                }
            }
        }
        let Some((last, _)) = tags.last() else {
            return Ok(Before::default());
        };
        let last = last * 1_000_000;
        let tags: Vec<String> = tags.into_iter().map(|(_, tag)| tag).collect();
        let commits = |of: &[&str]| -> Result<BTreeSet<String>, String> {
            let commits = git(&[&["rev-list"], of].concat())?;
            Ok(commits.lines().map(str::to_string).collect())
        };
        Ok(Before {
            commits: commits(&tags.iter().map(String::as_str).collect::<Vec<_>>())?,
            known: commits(&["--all"])?,
            tags,
            last,
        })
    }

    /// Whether what the number `seed` found on `commit` was there to be asked before the last one: the number had been drawn, and that release has the
    /// commit, or no branch and no tag of this clone has it.
    fn has(&self, commit: &str, seed: u64) -> bool {
        let is_known = self.known.contains(commit);
        seed < self.last && (self.commits.contains(commit) || !is_known)
    }
}

/// Where a copy of the cycle's store lies: its `state.json`, and `records/`.
const CYCLE: &str = "cycle";

/// How old that copy may be. (One that lies there since the last release says nothing of what was found since.)
const NEW: Duration = Duration::from_secs(2 * 3600);

/// The records of the cycle in the copy of its store at `store`: an error unless that is a new one, with each record that the cycle had read.
fn cycles(store: &Path) -> Result<PathBuf, String> {
    /// What of the cycle's state is asked here.
    #[derive(serde::Deserialize)]
    struct State {
        read: Vec<String>,
    }
    let state = store.join("state.json");
    let failed = |e: String| {
        format!(
            "{}: {e}: what random numbers found on `main` is in the cycle's store alone. Its `state.json`, and then its `records/`, have to be \
             copied to {} now, `state.json` with the time of the copy",
            state.display(),
            store.display()
        )
    };
    let made = std::fs::metadata(&state).and_then(|m| m.modified());
    let made = made.map_err(|e| failed(e.to_string()))?;
    if made.elapsed().is_ok_and(|old| old > NEW) {
        return Err(failed("older than two hours".into()));
    }
    let text = std::fs::read(&state).map_err(|e| failed(e.to_string()))?;
    let State { read } = serde_json::from_slice(&text).map_err(|e| failed(e.to_string()))?;
    let records = store.join("records");
    let names = read.iter().filter_map(|line| line.split(' ').next());
    let lacks: Vec<&str> = names.filter(|name| !records.join(name).is_file()).collect();
    match lacks.first() {
        Some(first) => Err(failed(format!(
            "{} records aren't here, {first} for one",
            lacks.len()
        ))),
        None => Ok(records),
    }
}

/// spec 035 FR34: an error unless all that random numbers found since the last release is answered on the programs of `commit`, of which a release
/// is made: by the records of every machine that lie here, and by those of the cycle.
pub(crate) fn answered(root: &Path, commit: &str) -> Result<String, String> {
    let own = super::dir(root);
    let dirs = [own.clone(), cycles(&own.join(CYCLE))?];
    let lean = slean_base::lean_release::VERSION;
    let (mut commits, mut leans) = (vec![commit], vec![lean]);
    let answers = slean_base::lean_release::ANSWERS_AS;
    let there = super::commits_with_records(root);
    if answers != lean {
        leans.push(answers);
        let twin = crate::same_but_release::twin(root, commit, answers, &there);
        commits.extend(twin.ok().map(String::as_str));
    }
    let reds = of(root, &commits, &leans, &dirs)?;
    match reds.open.is_empty() {
        true => Ok(reds.to_string()),
        false => Err(format!(
            "{reds}\n(each by `cargo xtask full-check --row LINE --seed N` on the release's commit; what no run can answer, by {ANSWERED})"
        )),
    }
}

const ANSWERED: &str = "a line of xtask/data/answered-by-hand.txt";

pub const USAGE: &str = "  reds [--commit REV]
      What random numbers have found since the last release, on whatever commit, and what of it no run has answered on the programs of REV, the commit
      checked out if none is given (spec 004 FR93): with the same numbers, and with the very case compared that was wrong. By the records in
      target/full-check/, those of all machines, and by a copy of the cycle's store, `state.json` and `records/`, in target/full-check/cycle/.
      `release publish --finalize` asks the same of a release's commit, and goes no further before it's zero.
";

/// `cargo xtask reds`.
pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(args, &["commit"])?;
    args.check(&["commit"])?;
    let root = crate::util::repo_root();
    let commit = format!("{}^{{commit}}", args.value("commit").unwrap_or("HEAD"));
    let commit = crate::git::out(&root, &["rev-parse", "--verify", &commit])?;
    println!("{}", answered(&root, commit.trim())?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{CRASHED, dir, tests as of_checks};
    use super::*;
    use slean_oracle::asked::Cases;

    const LEAN: &str = slean_base::lean_release::VERSION;
    const ROW: &str = "mutant-fuzz --seed {seed}";

    /// spec 004 FR93: a line answers the case that it names, of that number and that check, on that version of Lean: no other case beside it, none of
    /// another check that calls its cases alike, and what has no name only by a line that says so.
    #[test]
    fn a_line_answers_its_own_case_alone() {
        let list = "4.0.0 7 [a check] a.lean 12  # why\n4.0.0 8 [a check] -  # why\n";
        let lines = by_hand(list).unwrap();
        let found = |seed: u64, wrong: &[&str], said: &str| Found {
            right: false,
            said: said.into(),
            secs: 1,
            gib: 0.5,
            beside: None,
            seed: Some(seed),
            cases: Some(Cases {
                asked: "a".into(),
                wrong: wrong.iter().map(|w| w.to_string()).collect(),
                left_out: Default::default(),
            }),
        };
        let by = |twins, lean: &str, row: &str, found: &Found| {
            left(&lines, twins, lean, (row, found)) == (vec![], false)
        };
        let of = |twins, lean: &str, found: &Found| by(twins, lean, "a check --seed {seed}", found);
        let answered = |lean: &str, found: &Found| of(["4.9.0"; 2], lean, found);
        assert!(answered("4.0.0", &found(7, &["a.lean 12"], "1 differs")));
        assert!(!answered(
            "4.0.0",
            &found(7, &["a.lean 12", "b.lean 1"], "2 differ")
        ));
        assert!(!answered("4.0.0", &found(7, &["a.lean 1"], "1 differs")));
        assert!(!answered("4.0.0", &found(9, &["a.lean 12"], "1 differs")));
        assert!(!answered("4.0.1", &found(7, &["a.lean 12"], "1 differs")));
        assert!(!answered("4.0.0", &found(7, &["a.lean 12"], CRASHED)));
        assert!(!answered("4.0.0", &found(7, &[], "it ended")));
        // (a patch release that has the answers of the one before: its line stands for both, whichever of the two has it, and for no third one)
        let one = found(7, &["a.lean 12"], "1 differs");
        assert!(of(["4.0.1", "4.0.0"], "4.0.1", &one) && of(["4.0.0", "4.0.1"], "4.0.1", &one));
        assert!(!of(["4.0.1", "4.0.0"], "4.0.2", &one) && !of(["4.0.1", "4.0.2"], "4.0.1", &one));
        let crash = found(8, &[], "it ended");
        assert!(answered("4.0.0", &crash));
        // (the same number, asked by others)
        for row in ["a checker", "a", "another check"] {
            let answers = |f: &Found| by(["4.9.0"; 2], "4.0.0", row, f);
            assert!(!answers(&one) && !answers(&crash), "{row}");
        }
        assert!(by(["4.9.0"; 2], "4.0.0", "a check", &one));
    }

    /// The records of a test's repository.
    struct Records<'a>(&'a Path);

    impl Records<'_> {
        /// One of a run on `commit`, with these random numbers. `cases`: what it asked, what was wrong and what it left out.
        fn write(
            &self,
            (commit, landing): (&str, bool),
            seed: u64,
            right: bool,
            cases: Option<(&str, &[&str], &[&str])>,
        ) {
            static FILES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let n = FILES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let own = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<Vec<_>>();
            let cases = cases.map(|(asked, wrong, left_out)| Cases {
                asked: asked.into(),
                wrong: own(wrong).into_iter().collect(),
                left_out: (own(left_out).into_iter())
                    .map(|n| (n, "a limit".into()))
                    .collect(),
            });
            let found = Found {
                right,
                said: if right {
                    "all agree"
                } else {
                    "1 differs: b.lean"
                }
                .into(),
                secs: 1,
                gib: 0.5,
                beside: None,
                seed: Some(seed),
                cases,
            };
            let record = Record {
                commit: commit.into(),
                tree: super::super::files_of(self.0, commit).unwrap_or_default(),
                lean: LEAN.into(),
                landing,
                found: [(ROW.to_string(), found)].into(),
                ..Record::default()
            };
            let to = dir(self.0).join(format!("{commit}.{n}.json"));
            std::fs::write(to, serde_json::to_vec(&record).unwrap()).unwrap();
        }

        fn clear(&self) {
            std::fs::remove_dir_all(dir(self.0)).unwrap();
            std::fs::create_dir_all(dir(self.0)).unwrap();
        }

        fn asked(&self, commit: &str) -> Reds {
            of(self.0, &[commit], &[LEAN], &[dir(self.0)]).unwrap()
        }

        /// Why the one number that found something has no answer, if it hasn't.
        fn lacks(&self, commit: &str) -> Option<String> {
            let reds = self.asked(commit);
            assert_eq!(reds.found, 1, "{reds}");
            reds.open.first().cloned()
        }
    }

    /// spec 004 FR93: what random numbers found on any commit since the last release stands until a run with the same ones is right on the programs
    /// of the next one: not on others, not where the check asked something else with them, and not where the very case was left out, or the run
    /// doesn't say what it left out. (Until 1.23.0 a release was asked for the numbers that were wrong on its own programs alone.)
    #[test]
    fn what_random_numbers_found_on_any_commit_is_asked_of_the_release() {
        let r = of_checks::of_this_lean("reds");
        let w = r.dir();
        let git = |args: &[&str]| crate::commits::tests::git(&w, args);
        let last = of_checks::head(&w);
        git(&["tag", &format!("v{LEAN}-slean.1.0.0")]);
        let commit = |file: &str, text: &str| {
            r.commit(file, text, "a change");
            of_checks::head(&w)
        };
        let on_main = commit("ports/a/src/lib.rs", "a\n");
        let release = commit("ports/a/src/lib.rs", "b\n");
        git(&["tag", &format!("v{LEAN}-slean.1.1.0")]);
        let a_list = commit("engines/slean-oracle/data/a.txt", "1\n");
        let another = commit("ports/a/src/lib.rs", "c\n");
        let records = Records(&w);
        let since = u64::MAX / 2;
        // (what a build as a release's found, and what a landing's did)
        fn of_release(commit: &str) -> (&str, bool) {
            (commit, false)
        }
        fn of_landing(commit: &str) -> (&str, bool) {
            (commit, true)
        }
        let right = Some(("x", &[][..], &["c.lean 4"][..]));

        assert_eq!(records.asked(&release).found, 0);
        records.write(
            of_release(&on_main),
            7,
            false,
            Some(("x", &["b.lean 3"], &[])),
        );
        let lacks = |what: &str| {
            let said = records.lacks(&release).unwrap_or_default();
            assert!(
                said.contains(what) && said.contains("with 7: wrong on"),
                "{said}"
            );
        };
        lacks("no run with them was right on the release's programs");
        // right on others, or with a build that isn't a release's
        records.write(of_release(&on_main), 7, true, right);
        records.write(of_release(&another), 7, true, right);
        records.write(of_landing(&release), 7, true, right);
        lacks("no run with them was right on the release's programs");
        records.write(of_release(&release), 7, true, None);
        lacks("doesn't say what it left out");
        records.write(of_release(&release), 7, true, Some(("y", &[], &[])));
        lacks("asks something else with them");
        records.write(
            of_release(&release),
            7,
            true,
            Some(("x", &[], &["b.lean 3"])),
        );
        lacks("b.lean 3 is left out: a limit");
        records.write(of_release(&a_list), 7, true, right);
        assert_eq!(records.lacks(&release), None);

        // A run that asked the same with other words in the table, or in a landing, answers what a landing found; and one without a name for what it found
        // is answered where nothing was left out that may be it.
        for (wrong, left_out, is_answered) in [
            (Some(("x", &["b.lean 3"][..], &[][..])), "c.lean 3", true),
            (Some(("x", &["b.lean 3"], &[])), "b.lean 3", false),
            (Some(("x", &["b.lean 3"], &[])), "b.lean", false),
            (None, "c.lean 3", true),
            (None, "b.lean 5", false),
            (None, "case 5", false),
        ] {
            records.clear();
            records.write(of_landing(&on_main), 7, false, wrong);
            records.write(of_landing(&release), 7, true, Some(("x", &[], &[left_out])));
            assert_eq!(records.lacks(&release).is_none(), is_answered, "{left_out}");
        }

        // What had been found before the last release was asked then, but not what was found on its commit since.
        records.clear();
        records.write(of_release(&last), 7, false, None);
        records.write(of_release(&"0".repeat(40)), 8, false, None);
        assert_eq!(records.asked(&release).found, 0);
        records.write(of_release(&last), since, false, None);
        records.write(of_release(&"0".repeat(40)), since + 1, false, None);
        let reds = records.asked(&release);
        assert_eq!((reds.found, reds.open.len()), (2, 2));
        assert_eq!(reds.since, [format!("v{LEAN}-slean.1.0.0")]);
        let other = of(&w, &[&release], &["4.0.0"], &[dir(&w)]).unwrap();
        assert_eq!(other.found, 0);
        // (a release made on another machine, whose commit nobody has pushed here, says so by its files)
        let mut there = Record::of_file(
            &(std::fs::read_dir(dir(&w)).unwrap().flatten())
                .map(|e| e.path())
                .find(|p| p.to_string_lossy().contains(&"0".repeat(40)))
                .unwrap(),
            &"0".repeat(40),
        )
        .unwrap();
        there.tree = super::super::files_of(&w, &release).unwrap();
        assert!(super::super::has_programs_of(&w, &release, &there));
        there.tree = super::super::files_of(&w, &another).unwrap();
        assert!(!super::super::has_programs_of(&w, &release, &there));
        // (the one after it has both, and what was wrong on it)
        records.write(of_release(&another), 9, false, None);
        assert_eq!(records.asked(&another).since.len(), 2);
        assert_eq!(records.asked(&another).found, 3);
        // One that can't be read may be the one that says it.
        std::fs::write(dir(&w).join("half.json"), "{").unwrap();
        assert!(of(&w, &[&release], &[LEAN], &[dir(&w)]).is_err());
    }

    /// spec 004 FR79: what a landing takes for answered by hand is what the commit that lands says: no other list, and none that can't be read.
    #[test]
    fn a_landing_goes_by_its_own_list() {
        let r = crate::commits::tests::Repo::new("by-hand");
        let list = "xtask/data/answered-by-hand.txt";
        let w = r.dir();
        assert!(has_the_list_of(&w, "HEAD").is_err(), "it has none");
        r.commit(list, BY_HAND, "the list in this program");
        assert_eq!(has_the_list_of(&w, "HEAD"), Ok(()));
        r.commit(
            list,
            &format!("{BY_HAND}4.1.0 7 [a check] a.lean  # the same\n"),
            "a line more",
        );
        let e = has_the_list_of(&w, "HEAD").unwrap_err();
        assert!(e.contains("another list"), "{e}");
        assert_eq!(has_the_list_of(&w, "HEAD~1"), Ok(()));
    }

    /// spec 004 FR93: a line of the list answers one case of one number on one version of Lean, or, with `-`, what a run had no name for.
    #[test]
    fn a_case_that_somebody_looked_at_is_answered() {
        for line in by_hand(BY_HAND).unwrap() {
            // (also one that this version of Lean doesn't ask: `main`'s lines come with each merge)
            let is_there = super::super::TABLE.iter().any(|(row, _)| line.is_of(row));
            assert!(is_there, "no check of the table begins so: {}", line.check);
        }
        let line = |text| by_hand(text).map(|mut l| l.remove(0));
        let of = ByHand {
            lean: "4.1.0",
            seed: 7,
            check: "oracle a",
            case: "a.lean 3",
        };
        assert_eq!(
            line("# a word\n\n4.1.0 7 [oracle a] a.lean 3  # the same without a limit, x\n"),
            Ok(of)
        );
        for bad in [
            "4.1.0 7 [a] a.lean 3",
            "4.1.0 7 a.lean 3  # x",
            "4.1.0 7 [a]  # x",
            "4.1.0 7 [] a.lean  # x",
            "4.1.0 x [a] a.lean  # x",
            "4.1.0 7 [a] a.lean  # ",
        ] {
            assert!(by_hand(bad).is_err(), "{bad}");
        }
        let record = |lean: &str| Record {
            lean: lean.into(),
            ..Record::default()
        };
        let found = |said: &str, wrong: &[&str]| Found {
            right: false,
            said: said.into(),
            secs: 1,
            gib: 0.5,
            beside: None,
            seed: Some(7),
            cases: Some(Cases {
                wrong: wrong.iter().map(|n| n.to_string()).collect(),
                ..Cases::default()
            }),
        };
        let is_answered = |lines: &str, lean: &str, found: &Found| {
            let of = record(lean);
            let run = Run {
                of: &of,
                row: ROW,
                seed: 7,
                found,
            };
            run.lacks(&[], &by_hand(lines).unwrap()).is_none()
        };
        let (one, two) = (
            found("x", &["a.lean 3"]),
            found("x", &["a.lean 3", "b.lean 4"]),
        );
        let crash = found("2 process(es) crashed, the first: x", &["a.lean 3"]);
        let a = "4.1.0 7 [mutant-fuzz] a.lean 3  # x\n";
        assert!(is_answered(a, "4.1.0", &one) && !is_answered(a, "4.2.0", &one));
        let other = |line| !is_answered(line, "4.1.0", &one);
        assert!(other("4.1.0 8 [mutant-fuzz] a.lean 3  # x\n"));
        assert!(other("4.1.0 7 [oracle mutant-fuzz] a.lean 3  # x\n"));
        assert!(!is_answered(a, "4.1.0", &two) && !is_answered(a, "4.1.0", &crash));
        let more = |line: &str| format!("{a}4.1.0 7 [mutant-fuzz] {line}  # x\n");
        assert!(is_answered(&more("b.lean"), "4.1.0", &two));
        assert!(is_answered(&more("-"), "4.1.0", &crash));
        assert!(!is_answered(a, "4.1.0", &found("killed after 3000 s", &[])));
    }

    /// spec 004 FR93: the cycle's store has to be there, copied for this release, and whole.
    #[test]
    fn the_cycles_records_are_there() {
        let store = std::env::temp_dir().join(format!("slean-reds-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&store);
        std::fs::create_dir_all(store.join("records")).unwrap();
        let lacks = |what: &str| {
            let said = cycles(&store).unwrap_err();
            assert!(said.contains(what), "{said}");
        };
        lacks("state.json");
        let state = store.join("state.json");
        std::fs::write(
            &state,
            r#"{"main": [], "read": ["a.json 1.5 20", "b.json 2 30"]}"#,
        )
        .unwrap();
        std::fs::write(store.join("records/a.json"), "{}").unwrap();
        lacks("1 records aren't here, b.json");
        std::fs::write(store.join("records/b.json"), "{}").unwrap();
        assert_eq!(cycles(&store), Ok(store.join("records")));
        let old = std::time::SystemTime::now() - 2 * NEW;
        let file = std::fs::File::options().append(true).open(&state).unwrap();
        file.set_modified(old).unwrap();
        lacks("older than two hours");
        let _ = std::fs::remove_dir_all(&store);
    }
}
