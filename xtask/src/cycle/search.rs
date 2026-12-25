//! spec 004 FR89: the commit that made a check wrong, looked for on several machines at once. All of it is here as a question ([`Search::wants`])
//! and an answer ([`Search::ran`]), without a machine: what runs, and where, is the worker's.

use serde::{Deserialize, Serialize};

/// How a run of the check on a commit ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum Ended {
    Right,
    Wrong,
    /// The commit doesn't build, or a culprit can't be taken out of it: nobody knows.
    Nothing,
}

/// A commit to run the check on, with the commits to take out of it first.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Point {
    pub commit: String,
    pub without: Vec<String>,
}

impl Point {
    /// `commit` as it is.
    pub(crate) fn of(commit: &str) -> Point {
        Point {
            commit: commit.to_string(),
            without: vec![],
        }
    }
}

/// A commit that made the check wrong.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Culprit {
    pub commit: String,
    /// The last commit before it on which the check was right. None where it was asked only whether the last commit is right without it.
    pub right: Option<String>,
    /// Those between the two of which nobody knows: they don't build. The culprit may be one of them.
    pub unknown: Vec<String>,
}

/// How a search ended.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum End {
    /// Without its culprits the last commit is right.
    Right,
    /// The culprits can't be taken out of the last commit, and whether there are more is open; or, without one, the check can't be asked of the
    /// first commit.
    Open,
    /// The check is wrong on one machine alone, and right on others, on the same commit.
    OneMachine(String),
    /// The check is right in some runs and wrong in others: `wrong` of `runs` on `commit`, the first one, or on the last one, where it's wrong
    /// too seldom to say since when.
    Chance {
        commit: String,
        wrong: usize,
        runs: usize,
    },
}

/// What to do next.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Next {
    /// The check has to run there so many times, by one machine.
    Run(Point, usize),
    /// The runs that are on their way say it.
    Wait,
    /// It's over.
    Over,
}

/// How many runs say that a commit is the culprit: so many right ones on the commit before it, and wrong ones on it. (The two that began the
/// search count as one: they're why it began.) A check that takes long gets less, and nobody counts how often it's wrong if it's right at times.
const SURE: (usize, usize) = (4, 4);
const SURE_OF_A_LONG_ONE: (usize, usize) = (2, 2);

/// From how many minutes on a check takes long.
const LONG: u64 = 8;

/// How many runs on the last commit say how often a check is wrong that's right in other runs, and how many of them have to be wrong for a
/// search: a check that's wrong in fewer takes too many runs on each commit.
const RATE: usize = 8;
const OFTEN: usize = 3;

/// How many runs on one commit one machine does.
const AT_ONCE: usize = 3;

/// How many right runs say that a commit is right, where the check was wrong in `wrong` of [`RATE`] runs on one that isn't: in one of 500
/// commits that aren't, so many are right one after another.
fn right_runs(wrong: usize) -> usize {
    let often = wrong as f64 / (RATE + 1) as f64;
    ((0.002f64).ln() / (1.0 - often).ln()).ceil() as usize
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct Search {
    pub row: String,
    /// Of a check that goes by random numbers, those that it was wrong with.
    pub seed: Option<u64>,
    /// From the last commit on which the check was right, the first here, to the one on which it's wrong.
    pub commits: Vec<String>,
    pub culprits: Vec<Culprit>,
    /// Where the culprit that's looked for comes after: 0, then the last one found.
    from: usize,
    /// Commits that made another check wrong: is this one right without the first of them? Asked before anything else.
    guess: Vec<String>,
    /// [`SURE`], or less.
    sure: (usize, usize),
    /// How many right runs say that a commit is right: one, until a check was right where it had been wrong ([`right_runs`]).
    needs: usize,
    /// How the runs on the last commit end since then, until there are [`RATE`].
    rate: Option<Vec<Ended>>,
    runs: Vec<Run>,
    pub end: Option<End>,
}

/// One run of the check, by one machine.
#[derive(Clone, Debug, Serialize, Deserialize)]
struct Run {
    at: Point,
    ended: Ended,
    by: String,
}

/// Who asks for something to run.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Asks<'a> {
    pub machine: &'a str,
    /// What it has built last.
    pub here: Option<&'a Point>,
    /// Whether no other machine can run this check.
    pub only: bool,
}

/// What the runs on a commit say of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Is {
    Right,
    Wrong,
    Nothing,
    Open,
}

impl Search {
    /// `commits`: the last on which `row` was right, and all after it up to one on which it was wrong, twice, on the machine `by`. `guess`: those
    /// of them that made another check wrong.
    pub(crate) fn new(
        (row, minutes): (&str, u64),
        (seed, by): (Option<u64>, &str),
        commits: Vec<String>,
        guess: Vec<String>,
    ) -> Search {
        let long = minutes >= LONG;
        let mut s = Search {
            row: row.to_string(),
            seed,
            commits,
            culprits: vec![],
            from: 0,
            guess,
            sure: if long { SURE_OF_A_LONG_ONE } else { SURE },
            needs: 1,
            rate: None,
            runs: vec![],
            end: None,
        };
        // (with other random numbers it was right there, which says nothing of these)
        if seed.is_none() {
            s.add(0, Ended::Right, "");
        }
        s.add(s.commits.len() - 1, Ended::Wrong, by);
        s
    }

    fn add(&mut self, i: usize, ended: Ended, by: &str) {
        self.runs.push(Run {
            at: self.point(i),
            ended,
            by: by.to_string(),
        });
    }

    fn point(&self, i: usize) -> Point {
        Point {
            commit: self.commits[i].clone(),
            without: self.culprits.iter().map(|c| c.commit.clone()).collect(),
        }
    }

    /// How many runs on `p` were right, and how many wrong.
    fn counts(&self, p: &Point) -> (usize, usize) {
        let is = |r: &&Run, e: Ended| r.at == *p && r.ended == e;
        let of = |e: Ended| self.runs.iter().filter(|r| is(r, e)).count();
        (of(Ended::Right), of(Ended::Wrong))
    }

    fn is(&self, i: usize) -> Is {
        let p = self.point(i);
        // (one machine that can't build may be ill itself)
        let nothing = |r: &&Run| r.at == p && r.ended == Ended::Nothing;
        match self.counts(&p) {
            (_, 1..) => Is::Wrong,
            (right, 0) if right >= self.needs => Is::Right,
            _ if self.runs.iter().filter(nothing).count() > 1 => Is::Nothing,
            _ => Is::Open,
        }
    }

    /// The run on `p` by the machine `by` ended so.
    pub(crate) fn ran(&mut self, p: Point, ended: Ended, by: &str) {
        let last = self.commits.len() - 1;
        if self.asks_a_guess().as_ref() == Some(&p) {
            let guess = self.guess.remove(0);
            if ended == Ended::Right {
                self.culprits.push(Culprit {
                    commit: guess,
                    right: None,
                    unknown: vec![],
                });
                self.from = last;
                self.end = Some(End::Right);
            }
        }
        if let Some(rate) = &mut self.rate
            && p.commit == self.commits[last]
            && p.without.len() == self.culprits.len()
            && ended != Ended::Nothing
        {
            rate.push(ended);
        }
        let by = by.to_string();
        self.runs.push(Run { at: p, ended, by });
        self.go_on();
    }

    /// The last commit without the first of the guess.
    fn asks_a_guess(&self) -> Option<Point> {
        let commit = self.commits.last()?.clone();
        let without = vec![self.guess.first()?.clone()];
        Some(Point { commit, without })
    }

    /// The machine that alone says that the last commit is wrong, where others say in several runs that it's right.
    fn one_machine(&self) -> Option<&str> {
        let last = self.point(self.commits.len() - 1);
        let by = |e: Ended| {
            let of = self.runs.iter().filter(|r| r.at == last && r.ended == e);
            of.map(|r| r.by.as_str()).collect::<Vec<_>>()
        };
        let (right, wrong) = (by(Ended::Right), by(Ended::Wrong));
        let one = *wrong.first()?;
        let alone = wrong.iter().all(|w| *w == one) && !right.contains(&one);
        (alone && right.len() >= AT_ONCE).then_some(one)
    }

    /// Whether it's being found out how often the check is wrong.
    fn measures(&self) -> bool {
        self.rate.as_ref().is_some_and(|r| r.len() < RATE)
    }

    /// The commits that came after the last one, the check wrong on the newest: what's known stays.
    pub(crate) fn also(&mut self, commits: Vec<String>) {
        self.commits.extend(commits);
        self.end = None;
        self.go_on();
    }

    /// Whether it's `i` that made the check wrong, and the runs so far are enough to say so: the last right one before it.
    fn next_culprit(&self) -> Option<(usize, usize)> {
        let last = self.commits.len() - 1;
        let right = (self.from..=last)
            .rev()
            .find(|i| self.is(*i) == Is::Right)?;
        let wrong = (right + 1..=last).find(|i| self.is(*i) == Is::Wrong)?;
        Some((right, wrong))
    }

    /// Takes what the runs say so far: by chance or not, a culprit found, the end.
    fn go_on(&mut self) {
        while self.end.is_none() {
            let last = self.commits.len() - 1;
            let chance = |commit: usize, wrong, runs| End::Chance {
                commit: self.commits[commit].clone(),
                wrong,
                runs,
            };
            if let Some(one) = self.one_machine() {
                self.end = Some(End::OneMachine(one.to_string()));
                return;
            }
            let mixed = |r: &Run| {
                let (right, wrong) = self.counts(&r.at);
                right > 0 && wrong > 0
            };
            if self.rate.is_none() && self.runs.iter().any(mixed) {
                self.rate = Some(vec![]);
            }
            if let Some(rate) = &self.rate {
                if self.sure == SURE_OF_A_LONG_ONE {
                    let (right, wrong) = self.counts(&self.point(last));
                    self.end = Some(chance(last, wrong, right + wrong));
                    return;
                }
                if rate.len() < RATE {
                    return;
                }
                let wrong = rate.iter().filter(|e| **e == Ended::Wrong).count();
                if wrong < OFTEN {
                    self.end = Some(chance(last, wrong, rate.len()));
                    return;
                }
                self.needs = right_runs(wrong);
            }
            if self.is(self.from) == Is::Wrong {
                let (right, wrong) = self.counts(&self.point(self.from));
                self.end = Some(chance(self.from, wrong, right + wrong));
                return;
            }
            match (self.is(self.from), self.is(last)) {
                (_, Is::Right) => self.end = Some(End::Right),
                (Is::Nothing, _) | (_, Is::Nothing) => self.end = Some(End::Open),
                _ => {}
            }
            if self.end.is_some() {
                return;
            }
            let Some((right, wrong)) = self.next_culprit() else {
                return;
            };
            let between: Vec<usize> = (right + 1..wrong).collect();
            if between.iter().any(|i| self.is(*i) == Is::Open) || self.unsure(right, wrong) {
                return;
            }
            // Found. What's left is looked for without it: it and the one before it are the same then, which is right.
            let commit = |i: usize| self.commits[i].clone();
            let culprit = Culprit {
                commit: commit(wrong),
                right: Some(commit(right)),
                unknown: between.iter().map(|i| commit(*i)).collect(),
            };
            let runs = self.counts(&self.point(right)).0;
            self.culprits.push(culprit);
            self.from = wrong;
            for _ in 0..runs {
                self.add(wrong, Ended::Right, "");
            }
        }
    }

    /// Whether the pair, side by side but for commits that don't build, still lacks runs.
    fn unsure(&self, right: usize, wrong: usize) -> bool {
        let lacks = self.lacks(right, self.sure.0) > 0 || self.lacks(wrong, self.sure.1) > 0;
        self.rate.is_none() && lacks
    }

    fn lacks(&self, i: usize, runs: usize) -> usize {
        let (right, wrong) = self.counts(&self.point(i));
        runs.saturating_sub(right + wrong)
    }

    /// What the machine that `asks` has to run, where so many runs are on their way on each of `under_way`.
    pub(crate) fn wants(&self, under_way: &[(Point, usize)], asks: Asks) -> Next {
        if self.end.is_some() {
            return Next::Over;
        }
        let going_at = |p: &Point| {
            let of = under_way.iter().filter(|(u, _)| u == p);
            of.map(|(_, n)| n).sum::<usize>()
        };
        let going = |i: usize| going_at(&self.point(i));
        // `n` runs on a commit but for those that are there and on their way, as many as one machine does.
        let more = |i: usize, there: usize, n: usize| match n.saturating_sub(there + going(i)) {
            0 => Next::Wait,
            lacks => Next::Run(self.point(i), lacks.min(AT_ONCE)),
        };
        // Whether it's wrong on another machine, too: with no culprit yet, before all else.
        let first = self.point(self.commits.len() - 1);
        let mut by = self.runs.iter().filter(|r| r.at == first);
        let one = by.next().map(|r| r.by.as_str());
        if self.culprits.is_empty() && !asks.only && by.all(|r| Some(r.by.as_str()) == one) {
            return match Some(asks.machine) != one && going_at(&first) == 0 {
                true => Next::Run(first, if self.sure == SURE { AT_ONCE } else { 1 }),
                false => Next::Wait,
            };
        }
        if let Some(p) = self.asks_a_guess() {
            return match going_at(&p) {
                0 => Next::Run(p, 1),
                _ => Next::Wait,
            };
        }
        let last = self.commits.len() - 1;
        if self.measures() {
            return more(last, self.rate.as_ref().map_or(0, Vec::len), RATE);
        }
        let runs = |i: usize| {
            let (right, wrong) = self.counts(&self.point(i));
            right + wrong
        };
        for i in [self.from, last] {
            if self.is(i) == Is::Open {
                return more(i, runs(i), self.needs);
            }
        }
        let Some((right, wrong)) = self.next_culprit() else {
            return Next::Wait;
        };
        let open: Vec<usize> = (right + 1..wrong)
            .filter(|i| self.is(*i) == Is::Open)
            .collect();
        if !open.is_empty() {
            // (the runs that one commit needs go side by side)
            let begun = |i: &&usize| (1..self.needs).contains(&(going(**i) + runs(**i)));
            if let Some(i) = open.iter().find(begun) {
                return more(*i, runs(*i), self.needs);
            }
            // One that's being tried stands for itself: the next machine takes the middle of the widest part that's left between them.
            let parts = open.split(|i| going(*i) > 0);
            return match parts.max_by_key(|part| part.len()) {
                Some([]) | None => Next::Wait,
                Some(part) => more(part[part.len() / 2], 0, self.needs),
            };
        }
        let mut pair = [(wrong, self.sure.1), (right, self.sure.0)];
        pair.sort_by_key(|(i, _)| Some(&self.point(*i)) != asks.here);
        let runs = pair.iter().map(|(i, n)| more(*i, runs(*i), *n));
        runs.into_iter()
            .find(|n| *n != Next::Wait)
            .unwrap_or(Next::Wait)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn commits(n: usize) -> Vec<String> {
        (0..=n).map(|i| format!("c{i}")).collect()
    }

    fn number(commit: &str) -> usize {
        commit[1..].parse().unwrap()
    }

    fn search(minutes: u64, n: usize, guess: Vec<String>) -> Search {
        Search::new(("a", minutes), (None, "m0"), commits(n), guess)
    }

    /// The machine `m<i>`, one of several.
    fn asks(machine: &str) -> Asks<'_> {
        Asks {
            machine,
            ..Asks::default()
        }
    }

    /// Looks, `at_once` runs beside each other, in a world where `ends` says how a run on a commit ends that has none of the ones taken out:
    /// the search as it ended, how many rounds of runs it took, and how many runs.
    fn look(
        n: usize,
        at_once: usize,
        ends: &mut dyn FnMut(usize, &[usize]) -> Ended,
    ) -> (Search, usize, usize) {
        let mut s = search(3, n, vec![]);
        let (mut rounds, mut runs) = (0, 0);
        while s.wants(&[], asks("m1")) != Next::Over {
            let mut under_way = vec![];
            for i in 1..=at_once {
                if let Next::Run(p, n) = s.wants(&under_way, asks(&format!("m{i}"))) {
                    under_way.push((p, n));
                }
            }
            assert!(
                !under_way.is_empty(),
                "nothing runs, and it isn't over: {s:?}"
            );
            runs += under_way.len();
            rounds += 1;
            assert!(rounds < 200, "no end: {s:?}");
            for (i, (p, n)) in under_way.into_iter().enumerate() {
                let without: Vec<usize> = p.without.iter().map(|c| number(c)).collect();
                for _ in 0..n {
                    let ended = ends(number(&p.commit), &without);
                    s.ran(p.clone(), ended, &format!("m{}", i + 1));
                }
            }
        }
        (s, rounds, runs)
    }

    fn found(s: &Search) -> Vec<usize> {
        s.culprits.iter().map(|c| number(&c.commit)).collect()
    }

    /// One wrong from `culprit` on, unless that's taken out.
    fn one(culprit: usize) -> impl FnMut(usize, &[usize]) -> Ended {
        move |at, without| match at >= culprit && !without.contains(&culprit) {
            true => Ended::Wrong,
            false => Ended::Right,
        }
    }

    /// spec 004 FR89: the culprit is found wherever it is, with one machine and with many, and more machines need fewer rounds.
    #[test]
    fn one_culprit_is_found() {
        for n in 1..40 {
            for culprit in 1..=n {
                for at_once in [1, 3, 7] {
                    let (s, rounds, _) = look(n, at_once, &mut one(culprit));
                    assert_eq!(found(&s), [culprit], "of {n}, {at_once} at once");
                    assert_eq!(s.culprits[0].right, Some(format!("c{}", culprit - 1)));
                    assert_eq!(s.end, Some(End::Right));
                    // (the search itself, the runs that make sure, and one without the culprit)
                    let halves = (n as f64).log(at_once as f64 + 1.0).ceil() as usize;
                    let sure = [4, 3, 3][[1, 3, 7].iter().position(|k| *k == at_once).unwrap()];
                    assert!(
                        rounds <= halves + sure + 1,
                        "{rounds} rounds for {n}, {at_once} at once"
                    );
                }
            }
        }
    }

    /// spec 004 FR89: a second culprit behind the first is found as well, without the first one's revert on `main`.
    #[test]
    fn two_culprits_are_found() {
        for (a, b) in [(1, 2), (3, 17), (9, 10), (1, 20), (19, 20)] {
            let mut ends = |at: usize, without: &[usize]| {
                let stands = |c: usize| at >= c && !without.contains(&c);
                match stands(a) || stands(b) {
                    true => Ended::Wrong,
                    false => Ended::Right,
                }
            };
            let (s, ..) = look(20, 3, &mut ends);
            assert_eq!(found(&s), [a, b]);
            assert_eq!(s.end, Some(End::Right));
        }
    }

    /// A culprit that was repaired and one that came later: the later one is what's wrong now.
    #[test]
    fn one_that_was_repaired_is_not_told() {
        let mut ends = |at: usize, without: &[usize]| {
            let wrong = (3..6).contains(&at) || at >= 14 && !without.contains(&14);
            if wrong { Ended::Wrong } else { Ended::Right }
        };
        let (s, ..) = look(20, 7, &mut ends);
        assert_eq!(found(&s), [14]);
    }

    /// spec 004 FR89: commits that don't build are stepped over; where the culprit may be one of them, they're named.
    #[test]
    fn a_commit_that_does_not_build_is_stepped_over() {
        for broken in [vec![10], vec![4, 5, 6, 7], vec![11], vec![9, 10, 11, 12]] {
            let mut of = one(9);
            let mut ends = |at: usize, without: &[usize]| match broken.contains(&at) {
                true => Ended::Nothing,
                false => of(at, without),
            };
            let (s, ..) = look(16, 3, &mut ends);
            let first = (9..).find(|c| !broken.contains(c)).unwrap();
            assert_eq!(found(&s)[0], first, "{broken:?}");
            let unknown: Vec<usize> = s.culprits[0].unknown.iter().map(|c| number(c)).collect();
            let before = (0..9).rev().find(|c| !broken.contains(c)).unwrap();
            assert_eq!(unknown, (before + 1..first).collect::<Vec<_>>());
        }
    }

    /// A culprit that can't be taken out of the newest commit: it's found, and whether there's more stays open.
    #[test]
    fn one_that_cannot_be_taken_out_is_found() {
        let mut of = one(5);
        let mut ends = |at: usize, without: &[usize]| match without {
            [] => of(at, without),
            _ => Ended::Nothing,
        };
        let (s, ..) = look(12, 3, &mut ends);
        assert_eq!((found(&s), s.end), (vec![5], Some(End::Open)));
    }

    /// What `machine` is told to run.
    fn told(s: &Search, machine: &str) -> Point {
        let Next::Run(p, _) = s.wants(&[], asks(machine)) else {
            panic!("{machine}: {s:?}");
        };
        p
    }

    /// spec 004 FR89: before anything else the commit is asked on another machine, and one that's wrong on one machine alone has no culprit. Where
    /// no other can run the check, that one goes on.
    #[test]
    fn a_check_that_is_wrong_on_one_machine_alone_has_no_culprit() {
        let mut s = search(3, 9, vec![]);
        assert_eq!(s.wants(&[], asks("m0")), Next::Wait);
        let Next::Run(p, 3) = s.wants(&[], asks("m1")) else {
            panic!("{s:?}");
        };
        assert_eq!((&*p.commit, p.without.len()), ("c9", 0));
        for _ in 0..3 {
            s.ran(p.clone(), Ended::Right, "m1");
        }
        let one = End::OneMachine("m0".into());
        assert_eq!((found(&s), s.end), (vec![], Some(one)));

        let only = Asks {
            only: true,
            ..asks("m0")
        };
        let next = search(3, 9, vec![]).wants(&[], only);
        assert!(
            matches!(&next, Next::Run(p, 1) if p.commit == "c5"),
            "{next:?}"
        );
    }

    /// spec 004 FR89: a check that's right without the commit that made another one wrong needs no search of its own, and one that isn't gets it.
    #[test]
    fn what_made_another_check_wrong_is_tried_first() {
        let mut s = search(3, 20, vec!["c9".into(), "c4".into()]);
        s.ran(told(&s, "m1"), Ended::Wrong, "m1");
        for (guess, ends) in [("c9", Ended::Wrong), ("c4", Ended::Right)] {
            let p = told(&s, "m1");
            assert_eq!(
                (&*p.commit, &p.without[..]),
                ("c20", &[guess.to_string()][..])
            );
            assert_eq!(s.wants(&[(p.clone(), 1)], asks("m2")), Next::Wait);
            s.ran(p.clone(), ends, "m1");
        }
        assert_eq!((found(&s), &s.end), (vec![4], &Some(End::Right)));
        let mut other = search(3, 20, vec!["c9".into()]);
        other.ran(told(&other, "m1"), Ended::Wrong, "m1");
        other.ran(told(&other, "m1"), Ended::Wrong, "m1");
        assert!(told(&other, "m1").without.is_empty());
    }

    /// spec 004 FR89: a check that takes long is run once more on the two commits, and nobody counts how often it's wrong.
    #[test]
    fn a_long_check_is_not_run_over_and_over() {
        let mut s = search(25, 1, vec![]);
        s.ran(told(&s, "m1"), Ended::Wrong, "m1");
        let p = told(&s, "m1");
        assert_eq!(p.commit, "c0");
        let mut by_chance = s.clone();
        s.ran(p, Ended::Right, "m1");
        assert_eq!(found(&s), [1]);
        let last = by_chance.point(1);
        by_chance.ran(last, Ended::Right, "m2");
        assert!(
            matches!(&by_chance.end, Some(End::Chance { commit, wrong: 2, runs: 3 }) if commit == "c1")
        );
    }

    /// A check that can't be asked of the commit where it was right last: nobody knows since when it's wrong, and the search ends.
    #[test]
    fn a_first_commit_that_does_not_build_ends_the_search() {
        let mut s = Search::new(("a", 3), (Some(7), "m0"), commits(5), vec![]);
        s.ran(told(&s, "m1"), Ended::Wrong, "m1");
        for _ in 0..2 {
            let p = told(&s, "m1");
            assert_eq!(p.commit, "c0");
            s.ran(p, Ended::Nothing, "m1");
        }
        assert_eq!((found(&s), s.end), (vec![], Some(End::Open)));
    }

    /// Numbers that look random, the same in each run of the test.
    fn dice(seed: u64) -> impl FnMut() -> f64 {
        let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        move || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x >> 11) as f64 / (1u64 << 53) as f64
        }
    }

    /// spec 004 FR89: a check that's wrong in some runs, whatever the commit, is blamed on none: of 400 such searches, less than one in
    /// fifty names somebody.
    #[test]
    fn a_check_that_is_wrong_by_chance_is_nobodys() {
        let mut blamed = vec![];
        for seed in 0..400 {
            let mut roll = dice(seed);
            let often = [0.2, 0.35, 0.5, 0.7][seed as usize % 4];
            let mut ends = |_: usize, _: &[usize]| match roll() < often {
                true => Ended::Wrong,
                false => Ended::Right,
            };
            let (s, ..) = look(20, 3, &mut ends);
            if !s.culprits.is_empty() {
                blamed.push((seed, often, found(&s)));
            }
        }
        assert!(blamed.len() < 8, "{}: {blamed:?}", blamed.len());
    }

    /// spec 004 FR89: a commit since which a check is wrong in three of five runs is found, in four of five searches; and another one is named in
    /// hardly any.
    #[test]
    fn a_commit_that_made_a_check_wrong_at_times_is_found() {
        let (mut right, mut wrong) = (0, 0);
        for seed in 0..200 {
            let mut roll = dice(seed + 1000);
            let mut ends = |at: usize, without: &[usize]| {
                let wrong = at >= 7 && !without.contains(&7) && roll() < 0.6;
                if wrong { Ended::Wrong } else { Ended::Right }
            };
            let (s, ..) = look(16, 5, &mut ends);
            right += usize::from(found(&s) == [7]);
            wrong += usize::from(found(&s).iter().any(|c| *c != 7));
        }
        assert!(
            right >= 160 && wrong <= 4,
            "{right} right and {wrong} wrong of 200"
        );
    }

    /// spec 004 FR89: once its culprits are told, a check that's still wrong on a newer commit begins with the newer ones, without them.
    #[test]
    fn a_search_goes_on_with_newer_commits() {
        let mut wrong = one(4);
        let (mut s, ..) = look(9, 3, &mut wrong);
        assert_eq!(found(&s), [4]);
        s.also(vec!["c10".into(), "c11".into()]);
        let p = told(&s, "m1");
        assert_eq!(
            (&*p.commit, &p.without[..]),
            ("c11", &["c4".to_string()][..])
        );
        s.ran(p, Ended::Right, "m1");
        assert_eq!((found(&s), s.end), (vec![4], Some(End::Right)));
    }
}
