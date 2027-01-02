//! spec 004 FR89: what the cycle's machines do next: which checks still lack a run on `main`'s newest commit, which of them are wrong by their last
//! answer, on whatever commit that was, and since when. All of it is here without a machine or a file, so that a test goes through a day of it.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use super::search::{Asks, Culprit, End, Ended, Next, Point, Search};

/// A machine that nobody has heard of for so many seconds has lost its job to another one.
const LOST: u64 = 600;

/// How many minutes of a lane's checks go to one machine, where the first of them doesn't take longer: the answers that say most have to be
/// there soon.
const MINUTES: u64 = 12;

/// Since when is asked of so many checks at once, each on its own. What made one of them wrong is tried first with the next.
const AT_ONCE: usize = 4;

/// Of how many of `main`'s commits all is kept that was said. (The last right run of each check stays, however old.)
const KEPT: usize = 60;

/// That the commit's toolchain can be built, asked as if it were a check.
pub(crate) const BUILDS: &str = "slean";

/// How many jobs with a check may end without a word of it. Then it's wrong: something ends the whole run.
const SILENT: usize = 3;

/// A machine that nobody has heard of for so many seconds is gone: what it could do counts no more.
const GONE: u64 = 3600;

/// How many jobs in a row a machine may end without any answer, and for how many seconds it gets none after that.
const ILL: usize = 3;
const RESTS: u64 = 1800;

/// How many seconds a wrong answer of an older commit waits at most for the newest one's before it goes out.
const DOUBT: u64 = 3600;

/// The checks that noticed most of the mistakes that were made on purpose (Dec 25): they're asked twice as often as the others.
pub(crate) const FIRST: [&str; 9] = [
    "oracle soundness-corpus --exclude",
    "lake-slean-check",
    "oracle lean-tests --strict --no-latest --slean {lean} --slean-env SLEAN_DEBUG=recheck",
    "compiler-diff",
    "lake-repeats",
    "oracle mathlib-modules",
    "mathlib-edit-check",
    "oracle lean-tests --strict --no-latest --slean {lean}",
    "oracle edits",
];

/// A check, as the cycle deals it out.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Row {
    pub name: String,
    pub lane: String,
    pub minutes: u64,
    /// Whether it runs on a toolchain of the commit.
    pub build: bool,
    /// Whether each round has it. The others run in the time that's left.
    pub round: bool,
}

/// What the checks need that not every machine has: directories of the oracle's, which it would have to download, or that official Lean built, the sources of Rust's own library, and what builds slean for the
/// other systems; each with the checks that go by it, by what their names hold.
pub(crate) const NEEDS: [(&str, &[&str]); 5] = [
    (
        "src/mathlib4",
        &[
            "mathlib",
            "oracle edits",
            "oracle heartbeats",
            "kernel-exports",
        ],
    ),
    ("mathlib-modules", &["mathlib-edit-check"]),
    ("src/lean-bench", &["oracle edits", "oracle heartbeats"]),
    ("rust-src", &["session-stress --tsan"]),
    ("kits", &["release every-platform"]),
];

impl Row {
    /// What a machine has to have for it that not every one has.
    fn needs(&self) -> impl Iterator<Item = &'static str> {
        let is_its = |of_it: &[&str]| of_it.iter().any(|t| self.name.contains(t));
        NEEDS
            .iter()
            .filter(move |(_, of_it)| is_its(of_it))
            .map(|(what, _)| *what)
    }

    /// Whether a machine that `has` so much can run it.
    fn runs_with(&self, has: &Has) -> bool {
        self.needs().all(|what| has.contains(what))
    }

    fn is_random(&self) -> bool {
        self.name.contains("{seed}")
    }
}

/// The place of a check among [`FIRST`], or after them.
fn place(row: &str) -> usize {
    let first = FIRST.iter().position(|f| row.starts_with(f));
    first.unwrap_or(FIRST.len())
}

/// What a machine has: [`Row::needs`].
pub(crate) type Has = BTreeSet<String>;

/// What a run of a check said.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub(crate) struct Said {
    pub ended: Ended,
    pub text: String,
    pub seed: Option<u64>,
    /// The machine.
    pub by: String,
    /// Where its log lies in the store, if it's wrong.
    #[serde(default)]
    pub log: Option<String>,
}

/// What a machine does.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum Job {
    /// These checks on `main`'s commit, each with the seed that it was wrong with before, if there's one. `again`: with new random numbers.
    Rows {
        commit: String,
        rows: Vec<(String, Option<u64>)>,
        again: bool,
    },
    /// One check on another commit, to find since when it's wrong, `times` times.
    Try {
        row: String,
        seed: Option<u64>,
        point: Point,
        times: usize,
    },
}

impl Job {
    /// What runs, on which commit, and how many times.
    pub(crate) fn runs(&self) -> (Point, Vec<(String, Option<u64>)>, usize) {
        match self {
            Job::Rows { commit, rows, .. } => (Point::of(commit), rows.clone(), 1),
            Job::Try {
                row,
                seed,
                point,
                times,
            } => (point.clone(), vec![(row.clone(), *seed)], *times),
        }
    }
}

/// What's known of a machine.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Machine {
    has: Has,
    /// What it has built last.
    at: Option<Point>,
    /// How many jobs in a row it ended without any answer, and when the last of them.
    nothing: (usize, u64),
    /// When it was heard of last.
    #[serde(default)]
    heard: u64,
}

/// A job that a machine has.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Given {
    pub id: u64,
    pub machine: String,
    pub job: Job,
    /// When the machine was heard of last.
    pub heard: u64,
}

impl Given {
    /// Whether it's one of `main`'s rounds, and `row` one of its checks.
    pub(crate) fn has(&self, row: &str) -> bool {
        matches!(&self.job, Job::Rows { rows, .. } if rows.iter().any(|(r, _)| r == row))
    }
}

/// A wrong answer of a commit that isn't the newest: who repaired it since shouldn't hear of it, so the newest one is asked first.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub(crate) struct Doubt {
    row: String,
    on: String,
    said: Said,
    /// Since when it waits, once a machine has asked for a job.
    since: Option<u64>,
    /// The commit whose answer it waits for, and no later one's: the newest as a machine began to ask it. (Commits may land faster than that takes.)
    asks: Option<String>,
}

/// What goes out, once.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Tell {
    /// The commits whose authors hear it, beside those who hear all.
    pub about: Vec<String>,
    pub text: String,
    /// Whether it's about something that `main` hasn't got any more: whoever looks after the cycle hears that, and nobody else.
    #[serde(default)]
    pub gone: bool,
    /// When a machine took it to send it.
    #[serde(default)]
    taken: u64,
}

impl Tell {
    fn new(about: Vec<String>, text: String) -> Tell {
        Tell {
            about,
            text,
            gone: false,
            taken: 0,
        }
    }

    /// As if whoever took it had been lost.
    #[cfg(test)]
    pub(super) fn free(&mut self) {
        self.taken = 0;
    }
}

/// All that the cycle knows, in one file.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub(crate) struct State {
    /// `main`'s commits from the first that the cycle has seen, the newest last.
    pub main: Vec<String>,
    /// The checks of the newest one's table.
    pub rows: Vec<Row>,
    /// By commit and check, what its runs said.
    pub said: BTreeMap<String, BTreeMap<String, Said>>,
    /// The files of the store's `records/` that were read, each with its time and size.
    pub read: BTreeSet<String>,
    pub machines: BTreeMap<String, Machine>,
    /// When each check was given to a machine last, on whatever commit.
    pub asked: BTreeMap<String, u64>,
    /// By check, the machines whose jobs with it ended without a word of it since its last answer.
    pub silent: BTreeMap<String, Vec<String>>,
    pub given: Vec<Given>,
    #[serde(default)]
    pub doubts: Vec<Doubt>,
    pub searches: Vec<Search>,
    /// What has been told: wrong answers, culprits, and searches without one, each by its check and commit.
    pub told: BTreeSet<String>,
    /// What random numbers found, by check: it's asked with the same ones until it's right.
    pub finds: BTreeMap<String, u64>,
    pub next: u64,
    /// What nobody has sent yet.
    pub to_tell: Vec<Tell>,
    /// The checks that no machine can run, as far as that's told ([`State::nobodys`]).
    #[serde(default)]
    pub nobodys: BTreeSet<String>,
}

fn short(commit: &str) -> &str {
    commit.get(..10).unwrap_or(commit)
}

impl State {
    pub(crate) fn newest(&self) -> Option<&String> {
        self.main.last()
    }

    fn said_of(&self, commit: &str, row: &str) -> Option<&Said> {
        self.said.get(commit)?.get(row)
    }

    fn was(&self, commit: &str, row: &str) -> Option<Ended> {
        self.said_of(commit, row).map(|s| s.ended)
    }

    /// The place of the first of `main`'s commits at these `places` whose answer of `row` ended so.
    fn first(
        &self,
        mut places: impl Iterator<Item = usize>,
        row: &str,
        ended: Ended,
    ) -> Option<usize> {
        places.find(|i| self.was(&self.main[*i], row) == Some(ended))
    }

    /// The place of the newest commit whose answer of `row` is a wrong one that still stands: no commit after it is right, or, where it goes by random
    /// numbers, none with the same ones. What came since may not have been asked: where commits land faster than a round goes, the newest one has
    /// few answers.
    fn stands(&self, row: &str) -> Option<usize> {
        let mut places = (0..self.main.len()).rev();
        let said = |i: usize| Some((i, self.said_of(&self.main[i], row)?));
        let (i, said) = match self.finds.get(row) {
            Some(seed) => places
                .filter_map(said)
                .find(|(_, s)| s.ended == Ended::Wrong && s.seed == Some(*seed))?,
            None => places.find_map(said)?,
        };
        (said.ended == Ended::Wrong).then_some(i)
    }

    /// Whether `row` is one of the cycle's.
    fn is_ours(&self, row: &str) -> bool {
        row == BUILDS || self.rows.iter().any(|r| r.name == row)
    }

    /// The checks that are wrong by all that's known, whether the commit builds before all else, each with the place of the commit ([`Self::stands`]).
    fn wrong(&self) -> Vec<(String, usize)> {
        let all: BTreeSet<&String> = self.said.values().flat_map(BTreeMap::keys).collect();
        let ours = all.into_iter().filter(|row| self.is_ours(row));
        let mut wrong: Vec<(String, usize)> = ours
            .filter_map(|row| Some((row.clone(), self.stands(row)?)))
            .collect();
        wrong.sort_by_key(|(row, _)| (row != BUILDS, place(row)));
        wrong
    }

    /// Forgets `commits`, which `main` hasn't got any more, and what was looked for among them.
    pub(crate) fn lost(&mut self, commits: &[String]) {
        let is_lost = |c: &String| commits.contains(c);
        let lost: Vec<String> = self.main.iter().filter(|c| is_lost(c)).cloned().collect();
        self.main.retain(|c| !is_lost(c));
        self.said.retain(|c, _| !is_lost(c));
        self.searches.retain(|s| !s.commits.iter().any(is_lost));
        self.doubts.retain(|d| !is_lost(&d.on));
        if !lost.is_empty() {
            // (one of them may have been why)
            self.silent.clear();
        }
        for c in lost {
            let last = self.newest().map_or("", |c| short(c));
            let text = format!(
                "**`main` no longer has `{}`.** The cycle has forgotten it and goes on from `{last}`.",
                short(&c)
            );
            let about = vec![];
            self.say(format!("{c} is lost"), Tell::new(about, text));
        }
    }

    /// Takes `main` as it is now, the newest last, with the checks of its table. An error where it isn't what it was with more on top.
    pub(crate) fn main_is(&mut self, commits: &[String], rows: Vec<Row>) -> Result<(), String> {
        let from = match self.newest() {
            None => 0,
            Some(last) => match commits.iter().position(|c| c == last) {
                Some(i) => i + 1,
                // (another machine has seen a newer one)
                None if commits.last().is_some_and(|c| self.main.contains(c)) => return Ok(()),
                None => return Err(format!("`main` no longer has {}", short(last))),
            },
        };
        self.main.extend(commits[from..].iter().cloned());
        self.rows = rows;
        let old = self.main.len().saturating_sub(KEPT);
        let mut last_right = BTreeMap::new();
        for c in &self.main {
            for (row, s) in self.said.get(c).into_iter().flatten() {
                if s.ended == Ended::Right {
                    last_right.insert(row.clone(), c.clone());
                }
            }
        }
        for c in &self.main[..old] {
            if let Some(of) = self.said.get_mut(c) {
                of.retain(|row, _| last_right.get(row) == Some(c));
            }
        }
        self.said.retain(|_, of| !of.is_empty());
        Ok(())
    }

    /// What a run said of `row` on `main`'s `commit`, whoever ran it: a round of ours, or a landing. A wrong answer of the newest one goes out at once.
    pub(crate) fn heard_of(&mut self, commit: &str, row: &str, said: Said) {
        self.silent.remove(row);
        match said.ended {
            Ended::Wrong => self.tell_wrong(commit, row, &said),
            Ended::Right => self.is_gone(commit, row, said.seed),
            Ended::Nothing => {}
        }
        let known = said.seed.is_some() && self.finds.get(row).copied() == said.seed;
        match (said.ended, said.seed) {
            (Ended::Right, _) if known => drop(self.finds.remove(row)),
            (Ended::Wrong, Some(seed)) => {
                self.finds.entry(row.to_string()).or_insert(seed);
            }
            _ => {}
        }
        let of = self.said.entry(commit.to_string()).or_default();
        // Right once is right, but for other random numbers.
        let there = of.get(row).is_some_and(|s| s.ended == Ended::Right);
        if !there || said.ended == Ended::Wrong && said.seed.is_some() {
            of.insert(row.to_string(), said);
        }
    }

    /// Puts down that `row` is wrong on `commit`, before anybody knows whose it is. Once for wrong answers that follow one
    /// another, or with the same random numbers. Where that isn't the newest commit, that one is asked first ([`Doubt`]), and its answer goes out whatever has
    /// landed since. (On Dec 25, 2026 it went out where the commit still was the newest, and commits landed faster than a
    /// round went: a check stood wrong for hours, and the cycle, which knew it, told nobody. From then on each wrong answer went out at once, and
    /// on Dec 27 two of them named what had been repaired in one of the ten commits that came after.)
    fn tell_wrong(&mut self, commit: &str, row: &str, said: &Said) {
        let Some(at) = self.main.iter().position(|c| c == commit) else {
            return;
        };
        if !self.is_ours(row) {
            return;
        }
        let of = |c: &str| match said.seed {
            Some(seed) => format!("{row} is wrong with {seed}"),
            None => format!("{row} is wrong on {c}"),
        };
        let what = of(commit);
        let answers = |i: &usize| self.said_of(&self.main[*i], row).is_some();
        let beside = [
            (0..at).rev().find(answers),
            (at + 1..self.main.len()).find(answers),
        ];
        let told = |c: &String| {
            self.was(c, row) == Some(Ended::Wrong) && self.told.contains(&of(c.as_str()))
        };
        if beside.into_iter().flatten().any(|i| told(&self.main[i])) {
            self.told.insert(what);
            return;
        }
        let is_it = |d: &Doubt| d.row == row && d.said.seed == said.seed;
        let doubt = self.doubts.iter().position(is_it);
        let answers = |d: usize| self.doubts[d].asks.as_deref() == Some(commit);
        if at + 1 < self.main.len() && row != BUILDS && !doubt.is_some_and(answers) {
            if doubt.is_none() {
                self.doubts.push(Doubt {
                    row: row.to_string(),
                    on: commit.to_string(),
                    said: said.clone(),
                    since: None,
                    asks: None,
                });
                // (one that's right there already)
                let after = (at + 1..self.main.len()).rev();
                if let Some(right) = self.first(after, row, Ended::Right) {
                    let of = self.said_of(&self.main[right], row).and_then(|s| s.seed);
                    self.is_gone(&self.main[right].clone(), row, of);
                }
            }
            return;
        }
        if let Some(d) = doubt {
            self.doubts.remove(d);
        }
        self.say_wrong(at, row, said, what);
    }

    /// `row` is right on `commit`, with the random numbers `seed`, if it goes by such: so what an older commit said wrong isn't `main`'s any more.
    fn is_gone(&mut self, commit: &str, row: &str, seed: Option<u64>) {
        let place = |c: &str| self.main.iter().position(|m| m == c);
        let is_it = |d: &Doubt| d.row == row && d.said.seed == seed && place(&d.on) < place(commit);
        let Some(d) = self.doubts.iter().position(is_it) else {
            return;
        };
        let later = place(commit).zip(place(&self.doubts[d].on));
        let later = commits(later.map_or(0, |(new, old)| new - old));
        let d = self.doubts.remove(d);
        let mut text = format!(
            "**`{row}` was wrong on `{}`, and is right on `{}`,** {later} after it. `main` hasn't got it any more, or it's wrong by chance.",
            short(&d.on),
            short(commit)
        );
        text.push_str(&says(&d.said));
        let mut tell = Tell::new(vec![], text);
        tell.gone = true;
        self.say(format!("{row} is gone with {commit}"), tell);
    }

    /// Sees to the wrong answers that wait for the newest commit's: one that no machine can ask, or that has waited for [`DOUBT`], goes out as it is, and
    /// one whose machine was lost, or ended without a word of it, is asked again.
    fn see_to_doubts(&mut self, now: u64) {
        let Some(newest) = self.newest().cloned() else {
            return;
        };
        let broken = self.was(&newest, BUILDS) == Some(Ended::Wrong);
        let mut over = vec![];
        for mut d in std::mem::take(&mut self.doubts) {
            let row = self.rows.iter().find(|r| r.name == d.row);
            let can = |m: &Machine| {
                let runs = row.is_none_or(|r| r.runs_with(&m.has));
                now.saturating_sub(m.heard) < GONE && runs
            };
            let since = *d.since.get_or_insert(now);
            let anybody = row.is_some_and(|r| !(r.build && broken));
            if !anybody || !self.machines.values().any(can) || now.saturating_sub(since) >= DOUBT {
                over.push(d);
                continue;
            }
            d.asks.take_if(|c| !self.runs_on(c, &d.row));
            self.doubts.push(d);
        }
        for d in over {
            if let Some(at) = self.main.iter().position(|c| *c == d.on) {
                let what = match d.said.seed {
                    Some(seed) => format!("{} is wrong with {seed}", d.row),
                    None => format!("{} is wrong on {}", d.row, d.on),
                };
                self.say_wrong(at, &d.row, &d.said, what);
            }
        }
    }

    /// Puts down, as `what`, that `row` is wrong on the commit at `at`.
    fn say_wrong(&mut self, at: usize, row: &str, said: &Said, what: String) {
        let commit = self.main[at].clone();
        let with = (said.seed).map_or(String::new(), |seed| format!(" with the seed {seed}"));
        let mut text = format!("**`{row}` is wrong on `{}`{with}.**", short(&commit));
        let others = (said.seed).map_or("", |_| ", with other random numbers");
        let name = |i: usize| short(&self.main[i]);
        text.push_str(&match self.first((0..at).rev(), row, Ended::Right) {
            None => " It wasn't right on any commit before it that the cycle knows.".to_string(),
            Some(b) => format!(
                " It was right on `{}`, {} before{others}.",
                name(b),
                commits(at - b)
            ),
        });
        let after = at + 1..self.main.len();
        if let Some(again) = self.first(after.clone(), row, Ended::Right) {
            text.push_str(&format!(
                " It's right on `{}` after it{others}: whatever it was, `main` hasn't got it any more.",
                name(again)
            ));
        } else if at + 1 < self.main.len() {
            // (who reads it may have repaired it since, and nobody reverts what's gone)
            let newer = self.main.len() - 1 - at;
            let runs = |i: &usize| self.runs_on(&self.main[*i], row);
            text.push_str(&match after.rev().find(runs) {
                Some(i) => format!(
                    " `main` has {} more since, and it runs on `{}` now.",
                    commits(newer),
                    name(i)
                ),
                None => format!(
                    " `main` has {} more since, and nobody has asked one of them yet.",
                    commits(newer)
                ),
            });
        }
        if self.was(&commit, row) == Some(Ended::Right) {
            text.push_str(" Another run on the same commit was right.");
        }
        text.push_str(&says(said));
        let about = vec![];
        self.say(what, Tell::new(about, text));
    }

    /// Whether a machine is at `row` on `main`'s `commit` now.
    fn runs_on(&self, commit: &str, row: &str) -> bool {
        let of =
            |g: &Given| matches!(&g.job, Job::Rows { commit: c, .. } if c == commit) && g.has(row);
        self.given.iter().any(of)
    }

    /// The runs of `row` on other commits that machines are at.
    fn under_way(&self, row: &str) -> Vec<(Point, usize)> {
        let of = |g: &Given| match &g.job {
            Job::Try {
                row: r,
                point,
                times,
                ..
            } if r == row => Some((point.clone(), *times)),
            _ => None,
        };
        self.given.iter().filter_map(of).collect()
    }

    /// Begins to look for the reason of each check that's wrong by its last answer and was right on a commit before, and ends it for one that's right by
    /// now.
    fn look(&mut self) {
        let mut searches = std::mem::take(&mut self.searches);
        let at = |c: &String| self.main.iter().position(|m| m == c);
        let mut over = vec![];
        searches.retain_mut(|s| {
            let last = s.commits.last().and_then(at);
            let stands = self.stands(&s.row);
            // (right with other random numbers says nothing of these)
            let is_right = |i: &usize| {
                let said = self.said_of(&self.main[*i], &s.row);
                said.is_some_and(|x| x.ended == Ended::Right && x.seed == s.seed)
            };
            let right = (last.unwrap_or(0)..self.main.len()).rev().find(is_right);
            let found = s.seed.is_some() && self.finds.get(&s.row).copied() == s.seed;
            if let (false, Some(right)) = (found, right) {
                // (wrong again after that: from there it's another search)
                if stands.is_none() && s.end.is_none() {
                    over.push((s.row.clone(), s.commits.last().cloned(), right));
                }
                return false;
            }
            // (wrong on commits that came later: those are asked without the culprits)
            if let (Some(_), Some(last), Some(stands)) = (&s.end, last, stands)
                && last < stands
            {
                s.also(self.main[last + 1..=stands].to_vec());
            }
            true
        });
        for (row, last) in self.wrong() {
            // (whether it's wrong still is being asked)
            if self.doubts.iter().any(|d| d.row == row) {
                continue;
            }
            let open = searches.iter().filter(|s| s.end.is_none()).count();
            if open >= AT_ONCE || searches.iter().any(|s| s.row == row) {
                continue;
            }
            // (one that never was right has been told as that)
            let Some(before) = self.first((0..last).rev(), &row, Ended::Right) else {
                continue;
            };
            let Some(said) = self.said_of(&self.main[last], &row) else {
                continue;
            };
            let commits = self.main[before..=last].to_vec();
            let culprits = searches.iter().flat_map(|s: &Search| &s.culprits);
            let mut guess: Vec<String> = culprits.map(|c| c.commit.clone()).collect();
            guess.retain(|c| commits[1..].contains(c));
            guess.sort_by_key(at);
            guess.dedup();
            let minutes = self.rows.iter().find(|r| r.name == row);
            let minutes = minutes.map_or(0, |r| r.minutes);
            let by = (said.seed, said.by.as_str());
            searches.push(Search::new((&row, minutes), by, commits, guess));
        }
        self.searches = searches;
        for (row, was, right) in over {
            let right = self.main[right].clone();
            let text = format!(
                "**`{row}` is right again on `{}`,** and was wrong on `{}`. Nobody looks any more since when it was.",
                short(&right),
                was.as_ref().map_or("", |c| short(c))
            );
            let about = vec![];
            self.say(
                format!("{row} is right again on {right}"),
                Tell::new(about, text),
            );
        }
    }

    /// Puts down a line that goes out, once for each `what`.
    fn say(&mut self, what: String, tell: Tell) {
        if self.told.insert(what) {
            self.to_tell.push(tell);
        }
    }

    /// The checks that nobody has run on the newest commit, or runs there now, for a machine that `has` so much. First what needs what it has,
    /// then what was asked longest ago, so that nothing waits for ever where commits come faster than a round goes; one of [`FIRST`]
    /// counts as asked twice as long ago.
    fn lacking(&self, has: &Has, now: u64) -> Vec<&Row> {
        let Some(newest) = self.newest() else {
            return vec![];
        };
        let mut given = BTreeSet::new();
        for g in &self.given {
            if let Job::Rows { commit, rows, .. } = &g.job
                && commit == newest
            {
                given.extend(rows.iter().map(|(row, _)| row.as_str()));
            }
        }
        let is_open = |r: &Row| {
            let said = self.said_of(newest, &r.name);
            match self.finds.get(&r.name) {
                // (also a check that landings ask and no round does: what one of them said with other numbers is no answer to these)
                Some(seed) => said.is_none_or(|s| s.seed != Some(*seed)),
                None => r.round && said.is_none(),
            }
        };
        let lacks = |r: &&Row| is_open(r) && !given.contains(r.name.as_str()) && r.runs_with(has);
        let waits = |r: &Row| {
            let asked = self.asked.get(&r.name).copied().unwrap_or(0);
            let since = now.saturating_sub(asked) / 60;
            if place(&r.name) < FIRST.len() {
                2 * since
            } else {
                since
            }
        };
        let mut all: Vec<&Row> = self.rows.iter().filter(lacks).collect();
        all.sort_by_key(|r| {
            let long = std::cmp::Reverse(r.minutes);
            (
                r.needs().next().is_none(),
                std::cmp::Reverse(waits(r)),
                place(&r.name),
                long,
            )
        });
        all
    }

    /// One machine's part of `rows`: some of each lane that runs beside the others, or one that has to run by itself.
    fn part(&self, rows: Vec<&Row>) -> Vec<String> {
        let own = |r: &&Row| r.lane == "Alone";
        let busy = self
            .given
            .iter()
            .filter(|g| matches!(g.job, Job::Rows { .. }));
        if let Some(r) = rows.iter().find(|r| own(r))
            && (busy.count() > 1 || rows.iter().all(|r| own(&r)))
        {
            return vec![r.name.clone()];
        }
        let mut part = vec![];
        for lane in ["Lean", "Lake", "Code"] {
            let mut minutes = 0;
            for r in rows.iter().filter(|r| r.lane == lane) {
                if minutes == 0 || minutes + r.minutes <= MINUTES {
                    minutes += r.minutes;
                    part.push(r.name.clone());
                }
            }
        }
        part
    }

    /// The next job for a machine that `has` so much, if there's one. A third of the machines at most look since when a check is wrong as long
    /// as others lack a run; what time is left goes to new random numbers.
    pub(crate) fn next_job(&mut self, machine: &str, has: &Has, now: u64) -> Option<Given> {
        // (who asks has lost what it had)
        let there = |g: &Given| g.machine != machine && now.saturating_sub(g.heard) < LOST;
        for lost in self.given.iter().filter(|g| !there(g)) {
            if let Job::Rows { rows, .. } = &lost.job {
                rows.iter().for_each(|(row, _)| {
                    self.asked.remove(row);
                });
            }
        }
        self.given.retain(there);
        self.machines
            .retain(|name, m| name == machine || now.saturating_sub(m.heard) < GONE);
        let own = self.machines.entry(machine.to_string()).or_default();
        (own.has, own.heard) = (has.clone(), now);
        let rests = own.nothing.0 >= ILL && now.saturating_sub(own.nothing.1) < RESTS;
        self.nobodys();
        if rests {
            return None;
        }
        self.see_to_doubts(now);
        self.look();
        let newest = self.newest()?.clone();
        // (first of all: whoever hears of a wrong answer waits for that)
        let can = |d: &Doubt| {
            let row = self.rows.iter().find(|r| r.name == d.row);
            row.is_some_and(|r| r.runs_with(has))
        };
        let doubt = self.doubts.iter().position(|d| d.asks.is_none() && can(d));
        let doubt = doubt.map(|d| {
            let d = &mut self.doubts[d];
            d.asks = Some(newest.clone());
            Job::Rows {
                commit: newest.clone(),
                rows: vec![(d.row.clone(), d.said.seed)],
                again: false,
            }
        });
        let search = |s: &Self| {
            let here = s.machines.get(machine).and_then(|m| m.at.as_ref());
            s.searches.iter().find_map(|r| {
                let row = s.rows.iter().find(|row| row.name == r.row);
                let can = |has: &Has| row.is_none_or(|row| row.runs_with(has));
                if row.is_none() && r.row != BUILDS || !can(has) {
                    return None;
                }
                let only = s.machines.values().filter(|m| can(&m.has)).count() < 2;
                let asks = Asks {
                    machine,
                    here,
                    only,
                };
                match r.wants(&s.under_way(&r.row), asks) {
                    Next::Run(point, times) => Some(Job::Try {
                        row: r.row.clone(),
                        seed: r.seed,
                        point,
                        times,
                    }),
                    _ => None,
                }
            })
        };
        let broken = self.was(&newest, BUILDS) == Some(Ended::Wrong);
        let seeds = |rows: Vec<String>, s: &Self| {
            let with = |row: String| (row.clone(), s.finds.get(&row).copied());
            rows.into_iter().map(with).collect::<Vec<_>>()
        };
        let of = |rows: Vec<&Row>, again: bool, s: &Self| {
            let fits = |r: &&Row| !(r.build && broken);
            let rows = s.part(rows.into_iter().filter(fits).collect());
            let rows = seeds(rows, s);
            (!rows.is_empty()).then(|| Job::Rows {
                commit: newest.clone(),
                rows,
                again,
            })
        };
        let round = |s: &Self| of(s.lacking(has, now), false, s);
        let random = |s: &Self| {
            let may =
                |r: &&Row| r.is_random() && r.runs_with(has) && !s.finds.contains_key(&r.name);
            // (each machine begins somewhere else)
            let mut rows: Vec<&Row> = s.rows.iter().filter(may).collect();
            let first = s.next as usize % rows.len().max(1);
            rows.rotate_left(first);
            of(rows, true, s)
        };
        let looking = |g: &&Given| matches!(g.job, Job::Try { .. });
        let looking = self.given.iter().filter(looking).count();
        let job = doubt.or_else(|| match 3 * looking < self.given.len() + 1 {
            true => search(self).or_else(|| round(self)),
            false => round(self).or_else(|| search(self)),
        });
        let job = job.or_else(|| random(self))?;
        if let Job::Rows { rows, .. } = &job {
            let asked = rows.iter().map(|(row, _)| (row.clone(), now));
            self.asked.extend(asked);
        }
        self.next += 1;
        let given = Given {
            id: self.next,
            machine: machine.to_string(),
            job,
            heard: now,
        };
        self.given.push(given.clone());
        Some(given)
    }

    /// Whether a job is still its machine's, which says that it's at it, and what it found so far. (One that's wrong beside the others is asked
    /// on another machine meanwhile.)
    pub(crate) fn still(&mut self, given: &Given, so_far: Vec<(String, Said)>, now: u64) -> bool {
        if let Job::Rows { commit, .. } = &given.job {
            for (row, said) in so_far {
                self.heard_of(commit, &row, said);
            }
        }
        if let Some(own) = self.machines.get_mut(&given.machine) {
            own.heard = now;
        }
        self.see_to_doubts(now);
        let mut of = self.given.iter_mut().filter(|g| g.id == given.id);
        of.next().map(|g| g.heard = now).is_some()
    }

    /// What a job found, each run's answer. Of a job that another machine has by now they count all the same.
    pub(crate) fn done(&mut self, given: &Given, found: Vec<(String, Said)>, now: u64) {
        self.given.retain(|g| g.id != given.id);
        let (point, ..) = given.job.runs();
        let own = self.machines.entry(given.machine.clone()).or_default();
        (own.at, own.heard) = (Some(point), now);
        // (one that says that a commit doesn't build which others have built is ill, too)
        let builds = |(row, s): &(String, Said)| row != BUILDS || s.ended != Ended::Wrong;
        let answers = match &given.job {
            Job::Rows { commit, .. } => {
                let known = self.said.get(commit).and_then(|of| of.get(BUILDS));
                let elsewhere = known.is_some_and(|s| s.ended == Ended::Right);
                !found.is_empty() && (!elsewhere || found.iter().all(builds))
            }
            Job::Try { .. } => !found.is_empty(),
        };
        own.nothing = match answers {
            true => (0, now),
            false => (own.nothing.0 + 1, now),
        };
        if own.nothing.0 == ILL {
            let text = format!(
                "The machine {} ended {ILL} jobs in a row without an answer. It gets the next one in half an hour.",
                given.machine
            );
            let about = vec![];
            self.say(format!("{} {now}", given.machine), Tell::new(about, text));
        }
        match &given.job {
            Job::Rows { commit, rows, .. } => {
                let builds = !found
                    .iter()
                    .any(|(row, s)| row == BUILDS && s.ended == Ended::Wrong);
                for (row, _) in rows {
                    if builds && !found.iter().any(|(r, _)| r == row) {
                        self.is_silent(commit, row, &given.machine);
                    }
                }
                for (row, said) in found {
                    self.heard_of(commit, &row, said);
                }
            }
            Job::Try { row, point, .. } => {
                let mut ended: Vec<Ended> = found.iter().map(|(_, s)| s.ended).collect();
                if ended.is_empty() {
                    ended.push(Ended::Nothing);
                }
                if let Some(s) = self.searches.iter_mut().find(|s| s.row == *row) {
                    for ended in ended {
                        s.ran(point.clone(), ended, &given.machine);
                    }
                }
            }
        }
        self.see_to_doubts(now);
        self.tell();
        self.believe_the_others();
        self.look();
    }

    /// A job on `commit` ended without a word of `row`. (Where one machine alone says so, and others could, it's ill.)
    fn is_silent(&mut self, commit: &str, row: &str, by: &str) {
        self.asked.remove(row);
        let its = self.rows.iter().find(|r| r.name == row);
        let can = |m: &&Machine| its.is_none_or(|r| r.runs_with(&m.has));
        let others = self.machines.values().filter(can).count() > 1;
        let of = self.silent.entry(row.to_string()).or_default();
        of.push(by.to_string());
        let alone = of.iter().all(|m| m == by);
        if of.len() >= SILENT && !(alone && others) {
            let said = Said {
                ended: Ended::Wrong,
                text: format!(
                    "{} jobs, one after another, ended without a word of it",
                    of.len()
                ),
                seed: None,
                by: by.to_string(),
                log: None,
            };
            let find = self.finds.get(row).copied();
            self.heard_of(commit, row, said.clone());
            // (Told as any other. But on this commit it was asked with the numbers that it once was wrong with, and that's its answer to them: what a landing
            // said of it with others is none, and it would be asked for ever.)
            if let Some(seed) = find {
                let said = Said {
                    seed: Some(seed),
                    ..said
                };
                let of = self.said.entry(commit.to_string()).or_default();
                of.insert(row.to_string(), said);
            }
        }
    }

    /// Tells of a check that none of the machines has what it takes to run: it's asked of nobody, and nobody would hear that. Once, until one of them can again.
    ///
    /// (Dec 29: the machines had been replaced by some without Mathlib. The three checks that build something over it weren't asked for a day, and `main` got two commits
    /// that they would have been red on.)
    fn nobodys(&mut self) {
        let can = |r: &Row| self.machines.values().any(|m| r.runs_with(&m.has));
        let all: Vec<&Row> = self.rows.iter().filter(|r| r.round && !can(r)).collect();
        let new = all.iter().filter(|r| !self.nobodys.contains(&r.name));
        let line = |r: &&Row| {
            let needs: Vec<_> = r.needs().map(|what| format!("`{what}`")).collect();
            format!("- `{}`, which takes {}", r.name, needs.join(" and "))
        };
        let new: Vec<String> = new.map(line).collect();
        let all = all.iter().map(|r| r.name.clone()).collect();
        if !new.is_empty() {
            let text = format!(
                "**Nobody can run {} of the cycle's checks:** none of its {} machines has all that they take, in the oracle's directory. `main` isn't asked by them until one has.\n\n{}",
                new.len(),
                self.machines.len(),
                new.join("\n")
            );
            self.to_tell.push(Tell::new(vec![], text));
        }
        self.nobodys = all;
    }

    /// What was wrong on one machine alone, and right on others, is right.
    fn believe_the_others(&mut self) {
        let mut right = vec![];
        for s in &self.searches {
            if let (Some(End::OneMachine(one)), Some(commit)) = (&s.end, s.commits.last()) {
                let said = Said {
                    ended: Ended::Right,
                    text: format!("wrong on {one} alone"),
                    seed: s.seed,
                    by: String::new(),
                    log: None,
                };
                right.push((commit.clone(), s.row.clone(), said));
            }
        }
        for (commit, row, said) in right {
            self.heard_of(&commit, &row, said);
        }
    }

    /// Puts down what nobody has been told yet.
    fn tell(&mut self) {
        let mut tell = vec![];
        for s in &self.searches {
            let last = s.commits.last().map_or("", |c| c);
            let says = self.said_of(last, &s.row).map_or(String::new(), says);
            for c in &s.culprits {
                tell.push((format!("{} {}", s.row, c.commit), culprit(s, c, &says)));
            }
            if let Some(End::OneMachine(one)) = &s.end {
                let text = format!(
                    "**`{}` is wrong on the machine {one} alone,** and right on others, on `{}`.{says}",
                    s.row,
                    short(last)
                );
                let about = vec![];
                tell.push((format!("{} {last} on {one}", s.row), Tell::new(about, text)));
            }
            if s.end == Some(End::Open) && s.culprits.is_empty() {
                let text = format!(
                    "**`{}` is wrong on `{}`, and nobody knows since when:** it can't be asked of `{}`, the last one before.{says}",
                    s.row,
                    short(last),
                    short(&s.commits[0])
                );
                let about = vec![];
                tell.push((
                    format!("{} {last} since when", s.row),
                    Tell::new(about, text),
                ));
            }
            if let Some(End::Chance {
                commit,
                wrong,
                runs,
            }) = &s.end
            {
                // (what random numbers found in what was there before)
                let text = match s.seed {
                    Some(seed) => format!(
                        "**`{}` with the seed {seed} is wrong, and not since the last round: on `{}` too.**{says}",
                        s.row,
                        short(commit)
                    ),
                    None => format!(
                        "**`{}` is right in some runs and wrong in others:** wrong in {wrong} of {runs} on `{}`. No commit made it so \
                         by what the runs say.{says}",
                        s.row,
                        short(commit)
                    ),
                };
                let about = vec![];
                tell.push((
                    format!("{} {commit} by chance", s.row),
                    Tell::new(about, text),
                ));
            }
        }
        for (what, tell) in tell {
            self.say(what, tell);
        }
    }

    /// The first line that nobody has sent and nobody else is about to, for the machine that asks: it's gone once it's [`Self::sent`], and another
    /// machine's in ten minutes if it isn't.
    pub(crate) fn to_send(&mut self, now: u64) -> Option<Tell> {
        let free = |t: &&mut Tell| now.saturating_sub(t.taken) >= LOST;
        let tell = self.to_tell.iter_mut().find(free)?;
        tell.taken = now;
        Some(tell.clone())
    }

    pub(crate) fn sent(&mut self, tell: &Tell) {
        self.to_tell.retain(|t| t.text != tell.text);
    }

    /// The checks without an answer on the newest commit.
    pub(super) fn missing(&self) -> Vec<&Row> {
        let newest = self.newest().map_or("", |c| c);
        let lacks = |r: &&Row| r.round && self.said_of(newest, &r.name).is_none();
        self.rows.iter().filter(lacks).collect()
    }

    /// `cycle now`.
    pub(crate) fn shown(&self, now: u64) -> String {
        let Some(newest) = self.newest() else {
            return "nothing yet".into();
        };
        let missing: Vec<&str> = self.missing().iter().map(|r| r.name.as_str()).collect();
        let all = self.rows.iter().filter(|r| r.round).count();
        let mut lines = vec![format!(
            "`main` is at {}: {} of {all} checks have an answer",
            short(newest),
            all - missing.len(),
        )];
        for (row, at) in self.wrong() {
            let commit = &self.main[at];
            let text = self.said_of(commit, &row).map_or("", |s| &s.text);
            lines.push(format!("WRONG on {}: {row}: {text}", short(commit)));
        }
        for d in &self.doubts {
            let on = short(&d.on);
            lines.push(format!(
                "wrong on {on}, the newest is asked first: {}",
                d.row
            ));
        }
        for g in &self.given {
            let (point, rows, times) = g.job.runs();
            let names: Vec<&str> = rows.iter().map(|(row, _)| row.as_str()).collect();
            let at = now.saturating_sub(g.heard);
            let more = match point.without.len() {
                0 => String::new(),
                n => format!(" without {n}"),
            };
            lines.push(format!(
                "{} ({at} s ago): {}{more}, {times} time(s): {}",
                g.machine,
                short(&point.commit),
                names.join("; ")
            ));
        }
        for s in &self.searches {
            let culprits: Vec<&str> = s.culprits.iter().map(|c| short(&c.commit)).collect();
            lines.push(format!(
                "since when: {}, of {} commits, found {culprits:?}, {}",
                s.row,
                s.commits.len(),
                match &s.end {
                    None => "goes on".to_string(),
                    Some(end) => format!("{end:?}"),
                }
            ));
        }
        for (row, seed) in &self.finds {
            lines.push(format!("found with the seed {seed}: {row}"));
        }
        for row in missing {
            lines.push(format!("lacks {row}"));
        }
        lines.join("\n")
    }
}

/// So many commits.
fn commits(n: usize) -> String {
    match n {
        1 => "one commit".into(),
        n => format!("{n} commits"),
    }
}

/// What a run said, for whoever is told of it.
fn says(said: &Said) -> String {
    let mut text = format!("\n\nIt says: {}", said.text);
    if let Some(log) = &said.log {
        text.push_str(&format!("\n\nThe log: `{log}` in the cycle's directory."));
    }
    text
}

/// What the author of the commit that made a check wrong is told, and those who hear all.
fn culprit(s: &Search, c: &Culprit, says: &str) -> Tell {
    let (row, commit) = (&s.row, short(&c.commit));
    let mut text = match &c.right {
        Some(right) => format!(
            "**`{row}` is wrong since `{commit}`,** and right on `{}` before it.",
            short(right)
        ),
        None => format!(
            "**`{row}` is wrong since `{commit}`, too:** without it `{}` is right.",
            short(s.commits.last().map_or("", |c| c))
        ),
    };
    if !c.unknown.is_empty() {
        let names: Vec<&str> = c.unknown.iter().map(|c| short(c)).collect();
        let names = names.join("`, `");
        text.push_str(&format!(
            " It may be one of those between, which don't build: `{names}`."
        ));
    }
    text.push_str(says);
    if let Some(seed) = s.seed {
        text.push_str(&format!("\n\nThe seed: {seed}."));
    }
    let mut about = vec![c.commit.clone()];
    about.extend(c.unknown.iter().cloned());
    Tell::new(about, text)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(name: &str, lane: &str, minutes: u64) -> Row {
        Row {
            name: name.into(),
            lane: lane.into(),
            minutes,
            build: name != "lints",
            round: !name.starts_with("oracle elab-fuzz"),
        }
    }

    fn table() -> Vec<Row> {
        vec![
            row("oracle depths --slean {lean}", "Lean", 6),
            row(
                "oracle soundness-corpus --exclude tests/lean/adversarial",
                "Lean",
                5,
            ),
            row("oracle kernel-fuzz --seed {seed} --cases 4000", "Lean", 3),
            row("mathlib-edit-check --toolchain {toolchain}", "Lean", 26),
            row("lake-slean-check", "Lake", 5),
            row("lsp-replay --versions", "Lake", 10),
            row("edit-plans --seed {seed}", "Lake", 2),
            row("compiler-diff --sample 3000", "Lean", 3),
            row("lints", "Code", 3),
            row("session-stress", "Code", 7),
            row("oracle growth", "Alone", 8),
            row("oracle elab-fuzz --seed {seed}", "Lean", 1),
        ]
    }

    /// Which commits have which mistakes: a check that's wrong on each commit that has one, by its number, and not without it.
    struct World {
        state: State,
        mistakes: Vec<(usize, &'static str)>,
        machines: Vec<(String, Has, Option<Given>)>,
        now: u64,
        commits: Vec<String>,
        /// How many runs of a check there were.
        runs: usize,
    }

    fn number(commit: &str) -> usize {
        commit[1..].parse().unwrap()
    }

    impl World {
        fn new(machines: usize, mistakes: Vec<(usize, &'static str)>) -> World {
            let all = || NEEDS.iter().map(|(what, _)| what.to_string());
            let has = |i: usize| all().filter(|_| i < 2).collect();
            World {
                state: State::default(),
                mistakes,
                machines: (0..machines)
                    .map(|i| (format!("m{i}"), has(i), None))
                    .collect(),
                now: 0,
                commits: vec![],
                runs: 0,
            }
        }

        fn land(&mut self, n: usize) {
            for _ in 0..n {
                self.commits.push(format!("c{}", self.commits.len()));
            }
            self.state.main_is(&self.commits, table()).unwrap();
        }

        fn ends(&self, row: &str, commit: &str, without: &[String]) -> Ended {
            let stands = |(at, of): &(usize, &str)| {
                number(commit) >= *at && row.starts_with(of) && !without.contains(&format!("c{at}"))
            };
            match self.mistakes.iter().any(stands) {
                true => Ended::Wrong,
                false => Ended::Right,
            }
        }

        /// Each machine that's free asks for a job, and then all of them have done theirs.
        fn turn(&mut self) {
            self.begin();
            self.end();
        }

        fn begin(&mut self) {
            self.now += 60;
            for i in 0..self.machines.len() {
                let (name, has) = (self.machines[i].0.clone(), self.machines[i].1.clone());
                self.machines[i].2 = self.state.next_job(&name, &has, self.now);
            }
        }

        fn end(&mut self) {
            for i in 0..self.machines.len() {
                let Some(given) = self.machines[i].2.take() else {
                    continue;
                };
                let one = |row: &str, seed: Option<u64>, commit: &str, without: &[String]| {
                    let said = Said {
                        ended: self.ends(row, commit, without),
                        text: format!("{row} on {commit}"),
                        seed: row.contains("{seed}").then(|| seed.unwrap_or(self.now)),
                        by: given.machine.clone(),
                        log: None,
                    };
                    (row.to_string(), said)
                };
                let found: Vec<(String, Said)> = match &given.job {
                    Job::Rows { commit, rows, .. } => {
                        let mut found: Vec<(String, Said)> =
                            rows.iter().map(|(r, s)| one(r, *s, commit, &[])).collect();
                        found.push(one(BUILDS, None, commit, &[]));
                        found
                    }
                    Job::Try {
                        row,
                        seed,
                        point,
                        times,
                    } => {
                        vec![one(row, *seed, &point.commit, &point.without); *times]
                    }
                };
                self.runs += found.len();
                self.state.done(&given, found, self.now);
            }
        }

        /// Whose commits were named, and those that nobody was named for.
        fn told(&self) -> Vec<Vec<usize>> {
            let named =
                |t: &&Tell| !t.gone && !(t.text.contains("` is wrong on `") && t.about.is_empty());
            let of = |t: &Tell| t.about.iter().map(|c| number(c)).collect();
            self.state.to_tell.iter().filter(named).map(of).collect()
        }

        /// What went out as wrong before anybody was named: the first line of each.
        fn wrong(&self) -> Vec<&str> {
            let first = self
                .state
                .to_tell
                .iter()
                .filter_map(|t| t.text.lines().next());
            first.filter(|l| l.contains("` is wrong on `")).collect()
        }

        /// What was wrong on an older commit and isn't on a newer one: the first line of each.
        fn gone(&self) -> Vec<&str> {
            let gone = self.state.to_tell.iter().filter(|t| t.gone);
            gone.filter_map(|t| t.text.lines().next()).collect()
        }
    }

    /// spec 004 FR89: each check has an answer on the newest commit, each is given once, those that say most come first, a machine that has
    /// what few have takes what needs it, and one that measures runs by itself.
    #[test]
    fn a_round_runs_each_check_once() {
        let mut w = World::new(4, vec![]);
        w.land(1);
        let mut given = vec![];
        for (name, has) in [
            (
                "m0",
                &[
                    "src/mathlib4",
                    "mathlib-modules",
                    "src/lean-bench",
                    "rust-src",
                ][..],
            ),
            ("m2", &[]),
            ("m3", &[]),
            ("m4", &[]),
        ] {
            let has = has.iter().map(|h| h.to_string()).collect();
            let job = w.state.next_job(name, &has, 1).map(|g| g.job);
            let Some(Job::Rows {
                rows, again: false, ..
            }) = job
            else {
                panic!("{job:?}");
            };
            given.push(rows.into_iter().map(|(r, _)| r).collect::<Vec<_>>());
        }
        assert_eq!(
            given[0],
            [
                "mathlib-edit-check --toolchain {toolchain}",
                "lake-slean-check",
                "edit-plans --seed {seed}",
                "session-stress",
                "lints"
            ]
        );
        assert_eq!(
            given[1][0],
            "oracle soundness-corpus --exclude tests/lean/adversarial"
        );
        assert_eq!(given[1][1], "compiler-diff --sample 3000");
        assert!(
            given[2..].contains(&vec!["oracle growth".to_string()]),
            "{given:?}"
        );
        let mut all = given.concat();
        all.sort();
        let table = table().into_iter().filter(|r| r.round);
        let mut table: Vec<String> = table.map(|r| r.name).collect();
        table.sort();
        assert_eq!(all, table);

        let mut w = World::new(4, vec![]);
        w.land(1);
        for _ in 0..4 {
            w.turn();
        }
        assert_eq!(w.state.missing(), Vec::<&Row>::new());
        assert_eq!(w.told(), Vec::<Vec<usize>>::new());
    }

    /// spec 004 FR89: a day: commits land in groups while rounds run, some make a check wrong, two of them the same one, one makes two checks
    /// wrong; each is named, its author told once, and no other.
    #[test]
    fn a_day_names_each_culprit_once() {
        let mistakes = vec![
            (7, "lake-slean-check"),
            (13, "oracle depths"),
            (13, "session-stress"),
            (22, "lake-slean-check"),
            (31, "mathlib-edit-check"),
            (33, "oracle growth"),
        ];
        let mut w = World::new(9, mistakes);
        w.land(1);
        for _ in 0..6 {
            w.turn();
        }
        for n in [3, 6, 1, 9, 4, 12] {
            w.land(n);
            for _ in 0..25 {
                w.turn();
            }
        }
        let mut told = w.told();
        told.sort();
        assert_eq!(
            told,
            [vec![7], vec![13], vec![13], vec![22], vec![31], vec![33]]
        );
        // Each was told at once, too, as wrong on the commit that it was asked of. (The second one of `lake-slean-check` came on top of the first.)
        assert_eq!(w.wrong().len(), 5, "{:?}", w.wrong());
        let first = &w.state.to_tell[0].text;
        assert!(
            first.contains(
                "`lake-slean-check` is wrong on `c9`.** It was right on `c3`, 6 commits before.\n"
            ),
            "{first}"
        );
        let text = w.state.to_tell.iter().find(|t| t.about == ["c7"]);
        let text = &text.unwrap().text;
        assert!(
            text.contains("`lake-slean-check` is wrong since `c7`"),
            "{text}"
        );
        assert!(text.contains("right on `c6`"), "{text}");
        assert!(text.contains("lake-slean-check on c9"), "{text}");
    }

    /// spec 004 FR89: commits land with every turn, so that no answer is ever of the newest one: a wrong check goes out all the same, in the turn after the
    /// one that finds it, once the newest commit of that moment has said so too, and its culprit is named. One that's repaired by now goes to nobody but
    /// who looks after the cycle. (Dec 25, 2026: a day of that, and the cycle, which knew three checks to be wrong, had said nothing.)
    #[test]
    fn a_wrong_check_goes_out_however_fast_commits_land() {
        let mut w = World::new(9, vec![(40, "lake-slean-check"), (47, "oracle depths")]);
        w.land(1);
        for _ in 0..6 {
            w.turn();
        }
        let mut first = BTreeMap::new();
        for turn in 0..140 {
            w.begin();
            // (they land while the machines are at it)
            w.land(2);
            let newest = w.commits.len() - 1;
            w.end();
            for row in ["lake-slean-check", "oracle depths"] {
                let wrong = |s: &BTreeMap<String, Said>| {
                    s.iter()
                        .any(|(r, s)| r.starts_with(row) && s.ended == Ended::Wrong)
                };
                if w.state.said.values().any(wrong) {
                    let told = w.wrong().iter().any(|l| l.contains(row));
                    let since = *first.entry(row).or_insert(turn);
                    assert!(
                        told || since == turn,
                        "{row} is known to be wrong, and nobody was told"
                    );
                }
            }
            assert!(
                w.state
                    .said
                    .get(&w.commits[newest])
                    .is_none_or(|of| of.is_empty())
            );
        }
        let mut told = w.told();
        told.sort();
        assert_eq!(told, [vec![40], vec![47]]);
        assert_eq!(w.wrong().len(), 2, "once each: {:?}", w.wrong());
        assert_eq!(first.len(), 2);
        assert_eq!(w.gone(), [""; 0]);

        // One that was wrong for a while, repaired before anybody looked.
        let mut w = World::new(3, vec![]);
        w.land(1);
        for _ in 0..9 {
            w.turn();
        }
        w.land(4);
        let said = |ended, on: &str| Said {
            ended,
            text: format!("on {on}"),
            seed: None,
            by: "a".into(),
            log: None,
        };
        w.state.heard_of("c4", "lints", said(Ended::Right, "c4"));
        w.state.heard_of("c2", "lints", said(Ended::Wrong, "c2"));
        w.state.heard_of("c3", "lints", said(Ended::Wrong, "c3"));
        w.state.look();
        assert_eq!(w.wrong(), [""; 0]);
        assert_eq!(
            w.gone(),
            [
                "**`lints` was wrong on `c2`, and is right on `c4`,** 2 commits after it. `main` hasn't got it any more, or it's wrong by chance."
            ]
        );
        assert!(w.state.searches.is_empty());
        assert_eq!(w.state.wrong(), []);
        // One that the cycle hasn't, another Lean version's, isn't its business.
        w.state
            .heard_of("c4", "a check of another table", said(Ended::Wrong, "c4"));
        assert_eq!((w.wrong().len(), w.gone().len()), (0, 1));
    }

    /// spec 004 FR89: a wrong answer of a commit that isn't the newest: the newest one is asked by the next machine that's free, before all else, and
    /// what goes out is its answer. (Dec 27, 2026: two went out with "`main` has 10 commits more since, and nobody has asked one of them yet", and the
    /// repair was among the ten.) One that no machine can ask goes out as it is, and so does one that nobody has answered in an hour.
    #[test]
    fn a_wrong_answer_of_an_older_commit_waits_for_the_newest_ones() {
        let said = |ended| Said {
            ended,
            text: "it".into(),
            seed: None,
            by: "a".into(),
            log: None,
        };
        let world = |machines| {
            let mut w = World::new(machines, vec![]);
            w.land(1);
            w.turn();
            w.land(5);
            w
        };
        let asked = |w: &World| -> Vec<String> {
            let of = |m: &(String, Has, Option<Given>)| match &m.2.as_ref()?.job {
                Job::Rows { commit, rows, .. } if commit == "c5" && rows.len() == 1 => {
                    Some(rows[0].0.clone())
                }
                _ => None,
            };
            w.machines.iter().filter_map(of).collect()
        };
        // It's asked of the newest at once, by one machine alone, and wrong there, too, by the time that three more have landed.
        let mut w = world(3);
        w.state
            .heard_of("c2", "lake-slean-check", said(Ended::Wrong));
        assert_eq!(w.wrong(), [""; 0]);
        w.begin();
        let once = |a: Vec<String>| a.iter().filter(|r| *r == "lake-slean-check").count();
        assert_eq!(once(asked(&w)), 1);
        assert!(w.state.searches.is_empty());
        w.land(3);
        w.state
            .heard_of("c5", "lake-slean-check", said(Ended::Wrong));
        assert_eq!(w.wrong().len(), 1);
        assert_eq!(
            w.wrong()[0],
            "**`lake-slean-check` is wrong on `c5`.** It was right on `c0`, 5 commits before. `main` has 3 commits more since, and nobody has asked one of \
             them yet."
        );
        assert_eq!((w.gone().len(), w.state.doubts.len()), (0, 0));
        // Right there: whoever looks after the cycle hears it, with what the old answer said, and nobody looks for a culprit.
        let mut w = world(3);
        w.state.heard_of("c2", "lints", said(Ended::Wrong));
        w.begin();
        w.state.heard_of("c5", "lints", said(Ended::Right));
        w.state.look();
        assert_eq!((w.wrong().len(), w.gone().len()), (0, 1));
        assert!(w.state.to_tell[0].text.ends_with("It says: it"));
        assert!(w.state.to_tell[0].about.is_empty() && w.state.searches.is_empty());
        // The machine is lost: another one asks it.
        let mut w = world(1);
        w.state.heard_of("c2", "lints", said(Ended::Wrong));
        w.begin();
        assert_eq!(asked(&w), ["lints"]);
        w.now += LOST;
        let next = w.state.next_job("another", &Has::new(), w.now).unwrap();
        assert!(next.has("lints") && w.state.doubts.len() == 1);
        // One is at it for more than an hour.
        let mut w = world(1);
        w.state.heard_of("c2", "lints", said(Ended::Wrong));
        w.begin();
        let given = w.machines[0].2.clone().unwrap();
        assert!(w.state.still(&given, vec![], w.now + DOUBT - 1));
        assert_eq!(w.wrong(), [""; 0]);
        assert!(w.state.still(&given, vec![], w.now + DOUBT));
        assert_eq!(
            w.wrong(),
            [
                "**`lints` is wrong on `c2`.** It was right on `c0`, 2 commits before. `main` has 3 commits more since, and it runs on `c5` now."
            ]
        );
        // Nobody answers for an hour; and no machine there is has what it takes.
        let mut w = world(1);
        w.state.heard_of("c2", "lints", said(Ended::Wrong));
        w.begin();
        w.now += DOUBT;
        w.begin();
        assert_eq!(w.wrong().len(), 1);
        assert!(w.wrong()[0].starts_with("**`lints` is wrong on `c2`.**"));
        let mut w = world(1);
        w.machines[0].1.clear();
        w.state.heard_of(
            "c2",
            "mathlib-edit-check --toolchain {toolchain}",
            said(Ended::Wrong),
        );
        w.begin();
        assert_eq!(w.wrong().len(), 1);
        // Random numbers: right with others says nothing of these, with which the newest is asked.
        let mut w = world(1);
        let row = "oracle elab-fuzz --seed {seed}";
        let with = |ended, seed| Said {
            seed: Some(seed),
            ..said(ended)
        };
        w.state.heard_of("c2", row, with(Ended::Wrong, 7));
        w.state.heard_of("c5", row, with(Ended::Right, 8));
        assert_eq!((w.wrong().len(), w.gone().len()), (0, 0));
        w.begin();
        let job = w.machines[0].2.as_ref().map(|g| g.job.runs().1);
        assert_eq!(job, Some(vec![(row.to_string(), Some(7))]));
        w.state.heard_of("c5", row, with(Ended::Right, 7));
        assert_eq!((w.wrong().len(), w.gone().len()), (0, 1));
    }

    /// spec 004 FR89: a line stays until a machine has sent it: one that takes it and is lost, or whose program fails, leaves it to the next one.
    #[test]
    fn a_line_is_there_until_it_is_sent() {
        let mut state = State::default();
        for what in ["a", "b"] {
            state.say(what.into(), Tell::new(vec![], what.into()));
        }
        let text = |t: Option<Tell>| t.map(|t| t.text);
        let first = state.to_send(LOST).unwrap();
        assert_eq!(first.text, "a");
        assert_eq!(text(state.to_send(LOST)).as_deref(), Some("b"));
        assert_eq!(state.to_send(LOST + 1), None, "both are on their way");
        state.sent(&first);
        assert_eq!(
            text(state.to_send(2 * LOST)).as_deref(),
            Some("b"),
            "nobody sent it"
        );
        assert_eq!(state.to_tell.len(), 1);
    }

    /// spec 004 FR89: a check without a word counts on over the commits that land meanwhile, until it says something, and for one machine alone only
    /// where no other can run it.
    #[test]
    fn a_check_without_a_word_is_wrong_however_fast_commits_land() {
        let mut w = World::new(2, vec![]);
        w.land(1);
        w.begin();
        let silent = |w: &mut World, row: &str, by: &str| {
            w.land(1);
            let newest = w.commits.last().unwrap().clone();
            w.state.is_silent(&newest, row, by);
        };
        for _ in 0..2 * SILENT {
            silent(&mut w, "lints", "m0");
        }
        assert!(w.wrong().is_empty(), "m0 is ill: {:?}", w.wrong());
        silent(&mut w, "lints", "m1");
        assert_eq!(w.wrong().len(), 1);
        assert!(
            w.state.to_tell[0]
                .text
                .contains("7 jobs, one after another")
        );

        // An answer between them, and they count from the start.
        let ok = Said {
            ended: Ended::Right,
            text: "ok".into(),
            seed: None,
            by: "m1".into(),
            log: None,
        };
        for by in ["m0", "m1"] {
            silent(&mut w, "session-stress", by);
        }
        w.state.heard_of("c1", "session-stress", ok);
        silent(&mut w, "session-stress", "m0");
        assert_eq!(w.wrong().len(), 1);

        let mut w = World::new(1, vec![]);
        w.land(1);
        w.begin();
        for i in 0..SILENT {
            assert!(w.wrong().is_empty(), "after {i}");
            silent(&mut w, "lints", "m0");
        }
        assert_eq!(w.wrong().len(), 1, "nobody else can say");

        // One that nobody has heard of for an hour is nobody else.
        let mut w = World::new(2, vec![]);
        w.land(1);
        w.begin();
        w.end();
        for i in 0..SILENT {
            assert!(w.wrong().is_empty(), "after {i}");
            w.now += GONE;
            let next = w.state.next_job("m0", &Has::new(), w.now);
            assert!(next.is_some());
            silent(&mut w, "lints", "m0");
        }
        assert_eq!(w.wrong().len(), 1);
        assert_eq!(w.state.machines.len(), 1);
    }

    /// spec 004 FR89: a check that no machine can run is told, once; and once more where one could meanwhile.
    #[test]
    fn a_check_that_nobody_can_run_is_told() {
        let mut w = World::new(0, vec![]);
        w.land(1);
        w.begin();
        // (one that no round has is nobody's to miss)
        let mut another = row("oracle mathlib-modules --latest", "Lake", 10);
        another.round = false;
        w.state.rows.push(another);
        let of_it = |w: &World| {
            let told = w.state.to_tell.iter().map(|t| t.text.clone());
            let its = told.filter(|text| text.contains("Nobody can run"));
            its.collect::<Vec<_>>()
        };
        let of = |has: &[&str]| -> Has { has.iter().map(|n| n.to_string()).collect() };
        let asks = |w: &mut World, by: &str, has: &[&str]| w.state.next_job(by, &of(has), w.now);
        for _ in 0..3 {
            asks(&mut w, "m0", &[]);
            asks(&mut w, "m1", &[]);
        }
        let [text] = &of_it(&w)[..] else {
            panic!("once: {:?}", of_it(&w));
        };
        assert!(text.contains("1 of the cycle's checks"));
        assert!(
            text.ends_with(
                "- `mathlib-edit-check --toolchain {toolchain}`, which takes `src/mathlib4` and `mathlib-modules`"
            )
        );

        // One that has it comes, and goes.
        let all = ["src/mathlib4", "mathlib-modules"];
        let waits = |w: &World, has: &[&str]| {
            let all = w.state.lacking(&of(has), w.now);
            all.iter().any(|r| r.name.starts_with("mathlib-edit-check"))
        };
        assert!(waits(&w, &all) && !waits(&w, &all[..1]) && !waits(&w, &all[1..]));
        assert!(asks(&mut w, "m2", &all).is_some());
        asks(&mut w, "m0", &[]);
        assert_eq!(of_it(&w).len(), 1);
        w.now += GONE;
        asks(&mut w, "m0", &[]);
        assert_eq!(of_it(&w).len(), 2, "nobody has heard of m2 for an hour");
        asks(&mut w, "m0", &[]);
        assert_eq!(of_it(&w).len(), 2);
    }

    /// spec 004 FR89: a check that's repaired and made wrong again before anybody has looked is looked for from the repaired commit on.
    #[test]
    fn a_check_that_is_wrong_again_begins_another_search() {
        let mut w = World::new(1, vec![]);
        w.land(4);
        let said = |ended| Said {
            ended,
            text: String::new(),
            seed: None,
            by: "a".into(),
            log: None,
        };
        let commits = |w: &World| {
            w.state
                .searches
                .iter()
                .map(|s| s.commits.clone())
                .collect::<Vec<_>>()
        };
        w.state.heard_of("c0", "lints", said(Ended::Right));
        w.state.heard_of("c3", "lints", said(Ended::Wrong));
        w.state.look();
        assert_eq!(commits(&w), [["c0", "c1", "c2", "c3"]]);
        w.land(2);
        w.state.heard_of("c5", "lints", said(Ended::Right));
        w.land(2);
        w.state.heard_of("c7", "lints", said(Ended::Wrong));
        w.state.look();
        assert_eq!(commits(&w), [["c5", "c6", "c7"]]);
        assert_eq!(w.wrong().len(), 2, "{:?}", w.wrong());
        w.land(1);
        w.state.heard_of("c8", "lints", said(Ended::Right));
        w.state.look();
        assert!(w.state.searches.is_empty());
        let last = &w.state.to_tell.last().unwrap().text;
        assert!(
            last.contains("is right again on `c8`,** and was wrong on `c7`"),
            "{last}"
        );
    }

    /// spec 004 FR89: a round goes on beside the search: a third of the machines at most look for a culprit while checks lack a run.
    #[test]
    fn a_search_leaves_the_round_its_machines() {
        let mut w = World::new(1, vec![(2, "lake-slean-check")]);
        w.land(1);
        for _ in 0..9 {
            w.turn();
        }
        w.land(30);
        while w.state.was("c30", "lake-slean-check").is_none() {
            w.turn();
        }
        let (mut looking, mut of_the_round) = (0, 0);
        w.state
            .said
            .get_mut("c30")
            .unwrap()
            .retain(|r, _| r == "lake-slean-check");
        for i in 0..6 {
            match w
                .state
                .next_job(&format!("n{i}"), &Has::new(), w.now)
                .map(|g| g.job)
            {
                Some(Job::Try { .. }) => looking += 1,
                Some(Job::Rows { again: false, .. }) => of_the_round += 1,
                other => assert!(other.is_none() || of_the_round > 0, "{other:?}"),
            }
        }
        // (a third of those that are at work, and the first one)
        assert!(
            (1..=3).contains(&looking) && looking <= of_the_round,
            "{looking}, {of_the_round}"
        );
    }

    /// spec 004 FR89: the job of a machine that's gone goes to another one, and what the first one says later counts all the same.
    #[test]
    fn a_job_of_a_lost_machine_is_given_again() {
        let mut w = World::new(1, vec![]);
        w.land(1);
        let lost = w.state.next_job("a", &Has::new(), 0).unwrap();
        let other = w.state.next_job("b", &Has::new(), LOST - 1).unwrap();
        assert_ne!(other.job, lost.job);
        let again = w.state.next_job("c", &Has::new(), LOST + 1).unwrap();
        assert_eq!(again.job, lost.job);
        assert!(!w.state.still(&lost, vec![], LOST + 2));
        let said = Said {
            ended: Ended::Right,
            text: "ok".into(),
            seed: None,
            by: "a".into(),
            log: None,
        };
        w.state
            .done(&lost, vec![("lake-slean-check".into(), said)], LOST + 3);
        assert_eq!(w.state.was("c0", "lake-slean-check"), Some(Ended::Right));
    }

    /// spec 004 FR89: what random numbers find is asked of the last round's commit with the same ones: older than that, it's told as such and
    /// blamed on nobody; newer, its commit is found. It's asked with them on each commit until it's right.
    #[test]
    fn what_random_numbers_find_is_asked_of_the_round_before() {
        for (since, named) in [(0, false), (6, true)] {
            let mut w = World::new(2, vec![]);
            w.land(2);
            for _ in 0..9 {
                w.turn();
            }
            w.land(6);
            for _ in 0..3 {
                w.turn();
            }
            w.mistakes = vec![(since, "edit-plans")];
            for _ in 0..40 {
                w.turn();
            }
            let told = w.told();
            let expected = if named { vec![vec![6]] } else { vec![vec![]] };
            assert_eq!(told, expected, "{:?}", w.state.to_tell);
            let seed = w.state.finds["edit-plans --seed {seed}"].to_string();
            assert_eq!(w.wrong().len(), 1, "{:?}", w.wrong());
            assert!(w.wrong()[0].contains(&format!("with the seed {seed}")));
            let text = &w.state.to_tell[1].text;
            assert_eq!(text.contains("not since the last round"), !named, "{text}");
            assert!(text.contains(&seed), "{text}");
            // Repaired: the next commit is asked with that seed, and then it's no find any more.
            w.mistakes.clear();
            w.land(1);
            for _ in 0..6 {
                w.turn();
            }
            assert!(w.state.finds.is_empty());
            assert_eq!(w.state.to_tell.len(), 2);
        }
    }

    /// spec 004 FR89: what random numbers once found in a check that landings ask, and no round does, is asked again with the same ones, whatever landings
    /// said of it with others; once that's right, the check gets new ones like any. (`meta-fuzz` was wrong with one number on Dec 26, 2026, and had none for
    /// six days: no round asked it, and the turn for random numbers leaves out what has such a find.)
    #[test]
    fn what_a_landings_check_found_is_asked_until_it_is_right() {
        const ROW: &str = "oracle elab-fuzz --seed {seed}";
        let mut w = World::new(2, vec![]);
        let of_a_landing = |ended, seed| Said {
            ended,
            text: "a landing's".into(),
            seed: Some(seed),
            by: "a landing".into(),
            log: None,
        };
        let asked = |w: &World| {
            let given = w.machines.iter().filter_map(|m| m.2.as_ref());
            let rows = given.filter_map(|g| match &g.job {
                Job::Rows { rows, .. } => rows.iter().find(|(row, _)| row == ROW),
                Job::Try { .. } => None,
            });
            rows.map(|(_, seed)| *seed).collect::<Vec<_>>()
        };
        for (i, ended) in [Ended::Wrong, Ended::Right, Ended::Right]
            .into_iter()
            .enumerate()
        {
            w.land(1);
            let newest = w.commits[i].clone();
            w.state
                .heard_of(&newest, ROW, of_a_landing(ended, 7 + i as u64));
        }
        assert_eq!(w.state.finds.get(ROW), Some(&7));
        let mut seeds = vec![];
        for _ in 0..30 {
            w.begin();
            seeds.extend(asked(&w));
            w.end();
        }
        assert_eq!(seeds.first(), Some(&Some(7)), "{seeds:?}");
        assert!(w.state.finds.is_empty());
        assert!(
            seeds.len() > 1 && seeds[1..].iter().all(Option::is_none),
            "{seeds:?}"
        );

        // and one that's wrong with them still is asked once a commit
        w.mistakes = vec![(3, "oracle elab-fuzz")];
        w.land(1);
        w.state.heard_of("c3", ROW, of_a_landing(Ended::Wrong, 70));
        w.land(1);
        w.state.heard_of("c4", ROW, of_a_landing(Ended::Right, 71));
        let mut seeds = vec![];
        for _ in 0..30 {
            w.begin();
            seeds.extend(asked(&w));
            w.end();
        }
        assert_eq!(seeds, [Some(70)]);
        assert_eq!(w.state.finds.get(ROW), Some(&70));
    }

    /// spec 004 FR89: a check with such a find whose jobs end without a word of it is asked three times on a commit, like any, whatever a landing said of it there,
    /// and somebody hears of it. (By perf-db, who had it asked 200 times on one.)
    #[test]
    fn a_check_with_a_find_that_says_nothing_is_not_asked_for_ever() {
        for (row, a_landing_said) in [
            ("oracle elab-fuzz --seed {seed}", Some(Some(9))),
            ("oracle elab-fuzz --seed {seed}", Some(None)),
            ("oracle elab-fuzz --seed {seed}", None),
            ("edit-plans --seed {seed}", None),
        ] {
            let said = |ended, seed| Said {
                ended,
                text: "x".into(),
                seed,
                by: "y".into(),
                log: None,
            };
            let mut w = World::new(2, vec![]);
            w.land(1);
            w.state.heard_of("c0", row, said(Ended::Wrong, Some(7)));
            w.land(1);
            if let Some(seed) = a_landing_said {
                w.state.heard_of("c1", row, said(Ended::Right, seed));
            }
            let mut asked = 0;
            for _ in 0..60 {
                // (by turns: who asks first gets it)
                w.machines.rotate_left(1);
                w.begin();
                for i in 0..w.machines.len() {
                    let Some(given) = w.machines[i].2.take() else {
                        continue;
                    };
                    let Job::Rows { rows, .. } = &given.job else {
                        w.state.done(&given, vec![], w.now);
                        continue;
                    };
                    asked += rows.iter().filter(|(r, _)| r == row).count();
                    let others = rows.iter().filter(|(r, _)| r != row);
                    let right = |(r, seed): &(String, Option<u64>)| {
                        let seed = r.contains("{seed}").then(|| seed.unwrap_or(w.now));
                        (r.clone(), said(Ended::Right, seed))
                    };
                    let mut found: Vec<_> = others.map(right).collect();
                    found.push((BUILDS.to_string(), said(Ended::Right, None)));
                    w.state.done(&given, found, w.now);
                }
            }
            assert_eq!(asked, SILENT, "{row}, {a_landing_said:?}");
            assert_eq!(w.state.finds.get(row), Some(&7), "{row}");
            let told = w.state.to_tell.iter();
            let told = told.filter(|t| t.text.contains(row) && t.text.contains("without a word"));
            assert_eq!(
                told.count(),
                1,
                "{row}, {a_landing_said:?}: {:?}",
                w.state.to_tell
            );
        }
    }

    /// What's kept doesn't grow with `main`: each check's last right run stays, however old.
    #[test]
    fn the_state_stays_small() {
        let mut w = World::new(3, vec![]);
        w.land(1);
        for _ in 0..5 {
            w.turn();
        }
        let growth = w.state.said["c0"]["oracle growth"].clone();
        for i in 1..200 {
            w.land(1);
            w.turn();
            if i > 1 {
                for c in w.state.main.clone() {
                    w.state
                        .said
                        .entry(c.clone())
                        .or_default()
                        .remove("oracle growth");
                    if c == "c0" {
                        w.state
                            .said
                            .get_mut(&c)
                            .unwrap()
                            .insert("oracle growth".into(), growth.clone());
                    }
                }
                w.state.said.retain(|_, s| !s.is_empty());
            }
        }
        w.land(1);
        assert!(
            w.state.said.len() <= KEPT + table().len(),
            "{}",
            w.state.said.len()
        );
        assert!(w.state.said["c0"].contains_key("oracle growth"));
    }
}
