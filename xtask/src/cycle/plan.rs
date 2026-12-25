//! spec 004 FR89: what the cycle's machines do next: which checks still lack a run on `main`'s newest commit, which of them are wrong there, and
//! since when. All of it is here without a machine or a file, so that a test goes through a day of it.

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

/// How many jobs in a row a machine may end without any answer, and for how many seconds it gets none after that.
const ILL: usize = 3;
const RESTS: u64 = 1800;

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

impl Row {
    /// What a machine has to have for it that not every one has.
    fn needs(&self) -> Option<&'static str> {
        let of_it = [
            "mathlib",
            "oracle edits",
            "oracle heartbeats",
            "kernel-exports",
        ];
        let is = |t: &&str| self.name.contains(t);
        of_it.iter().any(|t| is(&t)).then_some("mathlib")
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

/// What goes out, once.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Tell {
    /// The commits whose authors hear it, beside those who hear all.
    pub about: Vec<String>,
    pub text: String,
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
    /// How many jobs on the newest commit ended without a word of a check.
    pub silent: BTreeMap<String, usize>,
    pub given: Vec<Given>,
    pub searches: Vec<Search>,
    /// What has been told: culprits, and searches without one, each by its check and commit.
    pub told: BTreeSet<String>,
    /// What random numbers found, by check: it's asked with the same ones until it's right.
    pub finds: BTreeMap<String, u64>,
    pub next: u64,
    /// What nobody has sent yet.
    pub to_tell: Vec<Tell>,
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

    /// Forgets `commits`, which `main` hasn't got any more, and what was looked for among them.
    pub(crate) fn lost(&mut self, commits: &[String]) {
        let is_lost = |c: &String| commits.contains(c);
        let lost: Vec<String> = self.main.iter().filter(|c| is_lost(c)).cloned().collect();
        self.main.retain(|c| !is_lost(c));
        self.said.retain(|c, _| !is_lost(c));
        self.searches.retain(|s| !s.commits.iter().any(is_lost));
        if !lost.is_empty() {
            // (they count for the newest, which is another now)
            self.silent.clear();
        }
        for c in lost {
            let last = self.newest().map_or("", |c| short(c));
            let text = format!(
                "**`main` no longer has `{}`.** The cycle has forgotten it and goes on from `{last}`.",
                short(&c)
            );
            let about = vec![];
            self.say(format!("{c} is lost"), Tell { about, text });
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
        if from < commits.len() {
            self.silent.clear();
        }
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

    /// What a run said of `row` on `main`'s `commit`, whoever ran it: a round of ours, or a landing.
    pub(crate) fn heard_of(&mut self, commit: &str, row: &str, said: Said) {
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

    /// Begins to look for the reason of each check that's wrong on the newest commit and was right on one before, and ends it for one that's
    /// right by now.
    fn look(&mut self) {
        let Some(newest) = self.newest().cloned() else {
            return;
        };
        let right = |s: &Self, row: &str| s.was(&newest, row) == Some(Ended::Right);
        let mut searches = std::mem::take(&mut self.searches);
        searches.retain(|s| !right(self, &s.row));
        let at = |c: &String| self.main.iter().position(|m| m == c);
        for s in &mut searches {
            // (wrong on commits that came later: those are asked without the culprits)
            let last = s.commits.last().and_then(at);
            if let (Some(_), Some(last)) = (&s.end, last)
                && last + 1 < self.main.len()
                && self.was(&newest, &s.row) == Some(Ended::Wrong)
            {
                s.also(self.main[last + 1..].to_vec());
            }
        }
        let ours = |row: &String| row == BUILDS || self.rows.iter().any(|r| r.name == *row);
        let wrong = self.said.get(&newest).into_iter().flatten();
        let wrong = wrong.filter(|(row, s)| s.ended == Ended::Wrong && ours(row));
        let mut wrong: Vec<(&String, &Said)> = wrong.collect();
        // (whether it builds before all else)
        wrong.sort_by_key(|(row, _)| (*row != BUILDS, place(row)));
        let mut since_ever = vec![];
        for (row, said) in wrong {
            let open = searches.iter().filter(|s| s.end.is_none()).count();
            if open >= AT_ONCE || searches.iter().any(|s| s.row == *row) {
                continue;
            }
            let last = self.main.len() - 1;
            let was_right = |i: &usize| self.was(&self.main[*i], row) == Some(Ended::Right);
            let Some(before) = (0..last).rev().find(was_right) else {
                since_ever.push(((*row).clone(), said.clone()));
                continue;
            };
            let commits = self.main[before..=last].to_vec();
            let culprits = searches.iter().flat_map(|s: &Search| &s.culprits);
            let mut guess: Vec<String> = culprits.map(|c| c.commit.clone()).collect();
            guess.retain(|c| commits[1..].contains(c));
            guess.sort_by_key(at);
            guess.dedup();
            let minutes = self.rows.iter().find(|r| r.name == *row);
            let minutes = minutes.map_or(0, |r| r.minutes);
            let by = (said.seed, said.by.as_str());
            searches.push(Search::new((row, minutes), by, commits, guess));
        }
        self.searches = searches;
        for (row, said) in since_ever {
            let text = format!(
                "**`{row}` is wrong on `{}`,** and wasn't right on any commit before it that the cycle knows.{}",
                short(&newest),
                says(&said)
            );
            let about = vec![];
            self.say(format!("{row} since ever"), Tell { about, text });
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
        let lacks = |r: &&Row| {
            r.round
                && self.said_of(newest, &r.name).is_none()
                && !given.contains(r.name.as_str())
                && r.needs().is_none_or(|n| has.contains(n))
        };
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
                r.needs().is_none(),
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
        let own = self.machines.entry(machine.to_string()).or_default();
        own.has = has.clone();
        if own.nothing.0 >= ILL && now.saturating_sub(own.nothing.1) < RESTS {
            return None;
        }
        self.look();
        let newest = self.newest()?.clone();
        let search = |s: &Self| {
            let here = s.machines.get(machine).and_then(|m| m.at.as_ref());
            s.searches.iter().find_map(|r| {
                let row = s.rows.iter().find(|row| row.name == r.row);
                let needs = row.and_then(Row::needs);
                let can = |has: &Has| needs.is_none_or(|n| has.contains(n));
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
            let may = |r: &&Row| {
                let needs = r.needs().is_none_or(|n| has.contains(n));
                r.is_random() && needs && !s.finds.contains_key(&r.name)
            };
            // (each machine begins somewhere else)
            let mut rows: Vec<&Row> = s.rows.iter().filter(may).collect();
            let first = s.next as usize % rows.len().max(1);
            rows.rotate_left(first);
            of(rows, true, s)
        };
        let looking = |g: &&Given| matches!(g.job, Job::Try { .. });
        let looking = self.given.iter().filter(looking).count();
        let job = match 3 * looking < self.given.len() + 1 {
            true => search(self).or_else(|| round(self)),
            false => round(self).or_else(|| search(self)),
        };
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
        let mut of = self.given.iter_mut().filter(|g| g.id == given.id);
        of.next().map(|g| g.heard = now).is_some()
    }

    /// What a job found, each run's answer. Of a job that another machine has by now they count all the same.
    pub(crate) fn done(&mut self, given: &Given, found: Vec<(String, Said)>, now: u64) {
        self.given.retain(|g| g.id != given.id);
        let (point, ..) = given.job.runs();
        let own = self.machines.entry(given.machine.clone()).or_default();
        own.at = Some(point);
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
            self.say(format!("{} {now}", given.machine), Tell { about, text });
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
        self.tell();
        self.believe_the_others();
        self.look();
    }

    /// A job on `commit` ended without a word of `row`.
    fn is_silent(&mut self, commit: &str, row: &str, by: &str) {
        self.asked.remove(row);
        let times = self.silent.entry(row.to_string()).or_insert(0);
        *times += 1;
        if *times == SILENT {
            let said = Said {
                ended: Ended::Wrong,
                text: format!("{SILENT} jobs on this commit ended without a word of it"),
                seed: None,
                by: by.to_string(),
                log: None,
            };
            self.heard_of(commit, row, said);
        }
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
                tell.push((format!("{} {last} on {one}", s.row), Tell { about, text }));
            }
            if s.end == Some(End::Open) && s.culprits.is_empty() {
                let text = format!(
                    "**`{}` is wrong on `{}`, and nobody knows since when:** it can't be asked of `{}`, the last one before.{says}",
                    s.row,
                    short(last),
                    short(&s.commits[0])
                );
                let about = vec![];
                tell.push((format!("{} {last} since when", s.row), Tell { about, text }));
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
                    Tell { about, text },
                ));
            }
        }
        for (what, tell) in tell {
            self.say(what, tell);
        }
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
        for (row, said) in self.said.get(newest).into_iter().flatten() {
            if said.ended == Ended::Wrong {
                lines.push(format!("WRONG {row}: {}", said.text));
            }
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
    Tell { about, text }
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
            let has = |i: usize| (i < 2).then(|| "mathlib".to_string()).into_iter().collect();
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
            self.now += 60;
            for i in 0..self.machines.len() {
                let (name, has) = (self.machines[i].0.clone(), self.machines[i].1.clone());
                self.machines[i].2 = self.state.next_job(&name, &has, self.now);
            }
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

        fn told(&self) -> Vec<Vec<usize>> {
            let of = |t: &Tell| t.about.iter().map(|c| number(c)).collect();
            self.state.to_tell.iter().map(of).collect()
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
            ("m0", &["mathlib"][..]),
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
        let text = &w.state.to_tell[0].text;
        assert!(
            text.contains("`lake-slean-check` is wrong since `c7`"),
            "{text}"
        );
        assert!(text.contains("right on `c6`"), "{text}");
        assert!(text.contains("lake-slean-check on c9"), "{text}");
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
            let text = &w.state.to_tell[0].text;
            assert_eq!(text.contains("not since the last round"), !named, "{text}");
            let seed = w.state.finds["edit-plans --seed {seed}"];
            assert!(text.contains(&seed.to_string()), "{text}");
            // Repaired: the next commit is asked with that seed, and then it's no find any more.
            w.mistakes.clear();
            w.land(1);
            for _ in 0..6 {
                w.turn();
            }
            assert!(w.state.finds.is_empty());
            assert_eq!(w.state.to_tell.len(), 1);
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
