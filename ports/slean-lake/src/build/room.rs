//! spec 031 FR147: when one more of a build's modules may begin: when the machine has room for what the last ones took.
//!
//! Nobody can say what a module takes before it has run, and no number of ours says it: it's what this very build has shown so far. What its process holds is looked at
//! whenever a module begins or ends, and each rise is shared out among those that were at work: what fell to one until its end is what it took. The next one begins
//! once there's as much as it and those at work are still to take, if each takes what the last ones took on average, and with room for some that take more, as the
//! largest of all did ([`Took::needs`]). Whoever waits goes in the order in which they came, and one always goes where no other is at work. So it's a guess that says
//! when a module begins, and nothing else goes by it: a wrong one costs time.
//!
//! **A module whose `lean` is a process of its own** holds all of its imports once more, and these are most of what it takes: 6.4 GB for Mathlib where everything is made at
//! once, as on a Mac, and 0.5 GB for `Init` alone. Such a process says itself what it holds as its imports are there ([`slean_base::imported`]), 2 or 3 s after it began, and Lake
//! knows how many modules each one imports. So what one held, for as many as it had, says what the next one's will hold ([`Room::imports`]); before one has said it, no other begins
//! beside it, and few do that have many more modules than any that has. What such a process takes on top is counted like what a module here takes. The system says how much each has, for as long as it's there, so they're looked at time
//! and again, not only when a module begins or ends: one that was alone at work would be gone before that.
//!
//! Pages of files are no reason to wait: the system gives them back first, and reads one again that's needed again.

use slean_base::imported::{Imported, Said};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// What a process holds, in bytes: of its own, of files, and the most of both that it ever held.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Holds {
    pub own: u64,
    pub files: u64,
    pub most: u64,
}

/// What modules took that have ended.
#[derive(Clone, Debug, Default)]
struct Took {
    /// The last ones.
    last: VecDeque<u64>,
    /// The largest of all.
    largest: u64,
}

impl Took {
    /// One more took `bytes`; as many as may run at once are the last ones.
    fn one(&mut self, bytes: u64, at_once: usize) {
        self.last.push_back(bytes);
        while self.last.len() > at_once.max(1) {
            self.last.pop_front();
        }
        self.largest = self.largest.max(bytes);
    }

    /// What `next` more of them would take, and those at work are still to take, which have `taken` so much by now: each as much as the last ones took on average, or
    /// `first` before one has ended, and together as much more as chance may have it. That's the largest's excess for one of them, and grows with the root of their
    /// number.
    fn needs(&self, first: u64, taken: &[u64], next: u64) -> u64 {
        let all: u64 = self.last.iter().sum();
        let usual = all.checked_div(self.last.len() as u64).unwrap_or(first);
        let left: u64 = taken.iter().map(|has| usual.saturating_sub(*has)).sum();
        let largest = taken.iter().fold(self.largest, |a, b| a.max(*b));
        let excess = u128::from(largest.saturating_sub(usual));
        let together = (excess * excess * (taken.len() as u128 + u128::from(next))).isqrt();
        left + next * usual + u64::try_from(together).unwrap_or(u64::MAX)
    }
}

/// A module at work in the build's own process.
#[derive(Clone, Debug)]
struct Here {
    /// [`Room::part`] as it began.
    began: u64,
    /// The least that the process held since, and the most that this rose by from there.
    least: u64,
    rose: u64,
}

impl Here {
    /// What the module has taken by now, `part` being the room's: what fell to it of each rise, and never more than the process rose by meanwhile, since what's given
    /// back and taken again falls to it each time.
    fn took(&self, part: u64) -> u64 {
        (part - self.began).min(self.rose)
    }
}

/// A module whose `lean` is a process of its own.
#[derive(Clone, Debug)]
struct Apart {
    /// How many modules it imports besides those of Lean's own library, where Lake knows it.
    imports: Option<u64>,
    /// The process, once it has begun, and what it held at most, once somebody has looked.
    pid: Option<u32>,
    most: Option<u64>,
    said: Said,
}

/// The modules of a build that are at work, and what they and those before them took.
#[derive(Clone, Debug)]
pub struct Room {
    /// How many may run at once.
    at_once: usize,
    /// What the build's own process held when it was looked at last.
    holds: Holds,
    /// What a module is taken to take before one has ended: as much as that process held of its own as the first one came.
    first: Option<u64>,
    /// What a module at work since the build began would have taken by now: its part of each rise.
    part: u64,
    /// Modules have their numbers in the order in which they came.
    next: u64,
    /// Those that wait for room, to begin or to go on in a process of their own.
    waits: BTreeSet<u64>,
    /// Those that wait to hear what the imports of the first process of its own hold: they hold up one another alone.
    hears: BTreeSet<u64>,
    /// Those at work in the build's own process.
    here: BTreeMap<u64, Here>,
    took: Took,
    /// Those at work in one of their own.
    apart: BTreeMap<u64, Apart>,
    /// What each of these took on top of its imports.
    took_apart: Took,
    /// What such processes said once their imports were there, by how many modules these were besides those of Lean's library: of several, the one that held the most.
    there: BTreeMap<u64, Imported>,
    /// The most that any held that can't say it.
    unsaid: u64,
}

impl Room {
    pub fn new(at_once: usize) -> Room {
        Room {
            at_once,
            holds: Holds::default(),
            first: None,
            part: 0,
            next: 0,
            waits: BTreeSet::new(),
            hears: BTreeSet::new(),
            here: BTreeMap::new(),
            took: Took::default(),
            apart: BTreeMap::new(),
            took_apart: Took::default(),
            there: BTreeMap::new(),
            unsaid: 0,
        }
    }

    /// The build's own process holds `holds` now, and the process of a module's own what `of` says of it, which `says` whether its imports are there.
    pub fn looks(
        &mut self,
        holds: Holds,
        of: impl Fn(u32) -> Option<u64>,
        says: impl Fn(u32) -> Said,
    ) {
        // (it may have held more in between, and given it back: only where that was more than ever does the system tell)
        let between = match holds.most > self.holds.most {
            true => holds.most.saturating_sub(holds.files),
            false => 0,
        };
        let most = holds.own.max(between);
        let rise = most.saturating_sub(self.holds.own);
        self.part += rise / self.here.len().max(1) as u64;
        for its in self.here.values_mut() {
            its.rose = its.rose.max(most.saturating_sub(its.least));
            its.least = its.least.min(holds.own);
        }
        self.holds = holds;
        for its in self.apart.values_mut() {
            let Some(pid) = its.pid else { continue };
            its.most = its.most.max(of(pid));
            if its.said == Said::NotYet {
                its.said = says(pid);
                // (one that imports nothing says nothing of what a module takes)
                if let Said::Is(there) = its.said
                    && there.modules > 0
                {
                    let known = its.imports.unwrap_or(there.modules);
                    let most = self.there.entry(known).or_insert(there);
                    if most.own < there.own {
                        *most = there;
                    }
                }
            }
            if its.said == Said::Never {
                self.unsaid = self.unsaid.max(its.most.unwrap_or(0));
            }
        }
    }

    /// Whether what the imports of a process will hold is a guess, whose module imports `known` modules besides those of Lean's library: none with as many has said it yet.
    fn is_guess(&self, known: Option<u64>) -> bool {
        known.is_some_and(|known| self.there.range(known..).next().is_none())
    }

    /// What the imports of a process will hold whose module imports `known` modules besides those of Lean's library: as much for each as those of the next larger one that has
    /// said it. That's a guess where it has more than any of these, and nobody knows how far it's off: Lean's own modules hold 170 KB each where the terms are made late,
    /// and Mathlib's 540. All that go by it at once are wrong together, so it's the more careful the more of them there are (`guesses`): one that has `x` times as many modules
    /// is taken to hold `x` times as much, and that `x` times more for each of them. So many small steps up cost nothing, and after a large one nearly all wait until the
    /// first has said it, which it does soon. Where nobody knows how many a process imports, it's what the largest held. Before anybody has said anything, it's as much
    /// as the build's own process has, which has such imports itself, or one that can't say it had.
    fn imports(&self, known: Option<u64>, guesses: i32) -> u64 {
        let Some(known) = known else {
            // (a `lean` that a lakefile's own code runs)
            let most = self.there.values().map(|there| there.own).max();
            return most.unwrap_or(self.holds.own.max(self.unsaid));
        };
        let larger = self.there.range(known..).next();
        let Some((its, there)) = larger.or_else(|| self.there.last_key_value()) else {
            return self.holds.own.max(self.unsaid);
        };
        // (with as many of Lean's own as that one has)
        let modules = there.modules.saturating_sub(*its) + known;
        let times = modules as f64 / there.modules as f64;
        let power = if larger.is_some() { 1 } else { 1 + guesses };
        (there.own as f64 * times.powi(power)) as u64
    }

    /// What the imports of the process `its` hold, or will.
    fn imports_of(&self, its: &Apart, guesses: i32) -> u64 {
        match its.said {
            Said::Is(there) => there.own,
            Said::NotYet | Said::Never => self.imports(its.imports, guesses),
        }
    }

    /// What has to be there for one more, or one more in a process of its own, `apart`, that imports so many modules besides those of Lean's library, if anybody knows.
    pub fn needs(&self, apart: Option<Option<u64>>) -> u64 {
        let first = self.first.unwrap_or(0);
        let here = self.here.values().map(|its| its.took(self.part));
        let here: Vec<u64> = here.collect();
        let on_their_way = self.apart.values().filter(|its| its.said == Said::NotYet);
        let go = on_their_way.map(|its| its.imports).chain(apart);
        let guesses = go.filter(|known| self.is_guess(*known)).count() as i32;
        // What the imports of those at work beside are still to hold and the new one's, and what each has taken on top.
        let mut imports = apart.map_or(0, |known| self.imports(known, guesses));
        let mut on_top = Vec::with_capacity(self.apart.len());
        for its in self.apart.values() {
            let (has, of) = (its.most.unwrap_or(0), self.imports_of(its, guesses));
            imports = imports.saturating_add(of.saturating_sub(has));
            on_top.push(has.saturating_sub(of));
        }
        let here = self.took.needs(first, &here, u64::from(apart.is_none()));
        let on_top = self
            .took_apart
            .needs(first, &on_top, u64::from(apart.is_some()));
        here.saturating_add(imports).saturating_add(on_top)
    }

    /// The number of a module that is to begin.
    pub fn comes(&mut self) -> u64 {
        self.first.get_or_insert(self.holds.own);
        self.next += 1;
        self.next
    }

    /// Whether nobody waits for the same who came before the module of this number.
    pub fn is_next(&self, module: u64) -> bool {
        let those = match self.is_to_hear(module) {
            true => &self.hears,
            false => &self.waits,
        };
        those.first().is_none_or(|first| module <= *first)
    }

    /// Whether the module of this number waits to hear what the imports of the first process of its own hold, and not for room.
    pub fn is_to_hear(&self, module: u64) -> bool {
        self.hears.contains(&module)
    }

    fn waits_no_more(&mut self, module: u64) {
        self.waits.remove(&module);
        self.hears.remove(&module);
    }

    /// Whether it's the turn of the module of this number, and there's room for it ([`Room::needs`]), or no other one is at work, whose end would make
    /// some. The second one in a process of its own waits until the first has said what its imports hold.
    fn goes(
        &mut self,
        module: u64,
        apart: Option<Option<u64>>,
        available: impl FnOnce() -> u64,
    ) -> bool {
        self.waits_no_more(module);
        let alone = self.here.is_empty() && self.apart.is_empty();
        let is_to_say = self.apart.values().any(|its| its.said == Said::NotYet);
        if apart.is_some() && !alone && self.there.is_empty() && is_to_say {
            self.hears.insert(module);
            return false;
        }
        let goes = self.is_next(module) && (alone || available() >= self.needs(apart));
        if !goes {
            self.waits.insert(module);
        }
        goes
    }

    /// Whether the module of this number begins now.
    pub fn begins(&mut self, module: u64, available: impl FnOnce() -> u64) -> bool {
        let goes = self.goes(module, None, available);
        if goes {
            self.has_begun(module);
        }
        goes
    }

    /// The module of this number has begun, whether there was room or not.
    pub fn has_begun(&mut self, module: u64) {
        self.waits_no_more(module);
        let its = Here {
            began: self.part,
            least: self.holds.own,
            rose: 0,
        };
        self.here.insert(module, its);
    }

    /// Whether the module of this number, whose `lean` has to be a process of its own and which `imports` so many modules besides those of Lean's library, if anybody knows,
    /// starts that now.
    pub fn goes_apart(
        &mut self,
        module: u64,
        imports: Option<u64>,
        available: impl FnOnce() -> u64,
    ) -> bool {
        self.here.remove(&module);
        self.apart_ends(module);
        let goes = self.goes(module, Some(imports), available);
        if goes {
            self.has_gone_apart(module, imports);
        }
        goes
    }

    /// The module of this number has a process of its own from now on, whether there was room or not.
    pub fn has_gone_apart(&mut self, module: u64, imports: Option<u64>) {
        self.waits_no_more(module);
        self.here.remove(&module);
        let its = Apart {
            imports,
            pid: None,
            most: None,
            said: Said::NotYet,
        };
        self.apart.insert(module, its);
    }

    /// Whether any module at work has a process of its own.
    pub fn has_any_apart(&self) -> bool {
        !self.apart.is_empty()
    }

    /// The process of its own of the module of this number is `pid`.
    pub fn is_apart(&mut self, module: u64, pid: u32) {
        if let Some(its) = self.apart.get_mut(&module) {
            its.pid = Some(pid);
        }
    }

    fn apart_ends(&mut self, module: u64) {
        let Some(its) = self.apart.remove(&module) else {
            return;
        };
        // (one that was gone before anybody looked, or before its imports were there, says nothing of the others)
        if let Some(most) = its.most.filter(|_| its.said != Said::NotYet) {
            let on_top = most.saturating_sub(self.imports_of(&its, 1));
            self.took_apart.one(on_top, self.at_once);
        }
    }

    /// The module of this number has ended.
    pub fn ends(&mut self, module: u64) {
        self.waits_no_more(module);
        self.apart_ends(module);
        if let Some(its) = self.here.remove(&module) {
            self.took.one(its.took(self.part), self.at_once);
        }
    }
}
