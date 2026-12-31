//! spec 033 FR2, FR15, DEC-6: which process checks which file of `slean check`, and when. Nothing here starts a process, reads or writes: whoever does ([`crate::check`]) tells what has happened and
//! asks what's next ([`Queue::next`]).
//!
//! Files that import the same are checked by one worker, which has that import; each is given to it as one of the command's places is free, and has a place until it's checked. One that can't share
//! a process has one of its own. What the command holds goes with nobody: a worker that goes down had only files with a place.
//!
//! A file that came after its worker had begun to import may find another import on the disk than the worker has. So its answer counts once the worker has been asked, after the file came, whether an
//! import would still read the same ([`Does::Asks`]). It's checked beside that question, and holds no place while its answer waits for it.
//!
//! **What holds of it** (`proofs/CheckedAsTheyCome.lean`): each file has one answer, by an import that read what was there at some time after the file had come; and as long as one has none there's something to do.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// What a file imports, as those have it in common that share a worker.
pub(crate) type Header = Arc<str>;

/// What's to be done next.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Does {
    /// A worker of this number starts, for the header of the file, which is given to it.
    Starts { worker: usize, file: usize },
    /// The worker is given the file.
    Gives { worker: usize, file: usize },
    /// The worker is asked whether its import is still what's on the disk.
    Asks { worker: usize },
    /// The file has a process of its own, with so many threads.
    Alone { file: usize, threads: usize },
    /// The worker gets no more files, and has none: it ends.
    Ends { worker: usize },
}

/// What's known of a header, for good.
#[derive(Default)]
struct Known {
    /// What its import took, once somebody has said it, in KiB.
    imported_kb: Option<u64>,
    /// It leaves something that several files can't share: each has a process of its own.
    is_apart: bool,
}

/// A header that files wait for, or that a worker has which takes more.
#[derive(Default)]
struct Its {
    /// The files that wait for a worker with it.
    waits: BTreeSet<usize>,
    /// The worker that takes them.
    worker: Option<usize>,
}

struct Worker {
    header: Header,
    /// What its import took, once it has said it, in KiB.
    imported_kb: Option<u64>,
    /// The files that it's at work on, and whether it has begun with each.
    files: BTreeMap<usize, bool>,
    /// Those that it has checked, whose answers don't count yet.
    checked: BTreeSet<usize>,
    /// Whether it has begun with any.
    has_begun: bool,
    /// Until when its import was what's on the disk: when it began to import, or was asked the last time that it said yes.
    is_so_at: u64,
    /// When it was asked and hasn't answered yet.
    asked: Option<u64>,
    /// When it was last given a file.
    used: u64,
    /// It was told to end.
    ends: bool,
}

impl Worker {
    /// Nobody waits for anything of it.
    fn is_idle(&self) -> bool {
        self.files.is_empty() && self.checked.is_empty()
    }
}

/// Whether there's room for one more process.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Room {
    Yes,
    No,
    /// Nobody can say before an import is there that's under way.
    NotYet,
}

/// A file that needs a process, and what for.
enum New {
    /// It has one of its own.
    Alone(usize),
    /// For its header, which no worker has.
    Worker(usize, Header),
}

pub(crate) struct Queue {
    /// How many files may be checked at once.
    places: usize,
    /// The memory for all processes, and what one needs whose import takes so much, for so many files at once.
    room_kb: u64,
    needs: fn(u64, usize) -> u64,
    /// Whether files may share a process at all.
    shares: bool,
    /// Whether more may come.
    is_open: bool,
    /// The header of each file that has no answer, and when it came. `None` for a header that nobody can read.
    files: HashMap<usize, (Option<Header>, u64)>,
    known: HashMap<Header, Known>,
    headers: HashMap<Header, Its>,
    /// The workers that are there, those among them that get no more files.
    workers: BTreeMap<usize, Worker>,
    /// The files that wait for a process of their own, and those that have one, with what its import took, once it has said it.
    waits_alone: BTreeSet<usize>,
    alone: BTreeMap<usize, Option<u64>>,
    /// Since when the first that needs a process waits for room.
    waits_since: Option<u64>,
    /// Workers have their numbers in the order in which they started.
    started: usize,
    now: u64,
}

impl Queue {
    pub fn new(places: usize, shares: bool, room_kb: u64, needs: fn(u64, usize) -> u64) -> Queue {
        Queue {
            places: places.max(1),
            room_kb,
            needs,
            shares,
            is_open: true,
            files: HashMap::new(),
            known: HashMap::new(),
            headers: HashMap::new(),
            workers: BTreeMap::new(),
            waits_alone: BTreeSet::new(),
            alone: BTreeMap::new(),
            waits_since: None,
            started: 0,
            now: 0,
        }
    }

    fn tick(&mut self) -> u64 {
        self.now += 1;
        self.now
    }

    // ---- What has happened ----------------------------------------------------------------------------------------------------------------------------

    /// The file `file` has come, whose header this is, if anybody can read it.
    pub fn comes(&mut self, file: usize, header: Option<Header>) {
        let now = self.tick();
        self.files.insert(file, (header, now));
        self.waits(file);
    }

    /// No file comes any more. (So who waits by itself for a worker that isn't there would be the only one that this one has.)
    pub fn no_more_come(&mut self) {
        self.is_open = false;
        let is_only = |its: &Its| its.worker.is_none() && its.waits.len() == 1;
        let only = self.headers.extract_if(|_, its| is_only(its));
        self.waits_alone.extend(only.flat_map(|(_, its)| its.waits));
    }

    /// The file waits for a worker of its header's, or for a process of its own where it can't have that.
    fn waits(&mut self, file: usize) {
        let header = self.files.get(&file).and_then(|(header, _)| header.clone());
        let is_apart = |h: &Header| self.known.get(h).is_some_and(|its| its.is_apart);
        match header.filter(|h| self.shares && !is_apart(h)) {
            Some(header) => self.headers.entry(header).or_default().waits.insert(file),
            None => self.waits_alone.insert(file),
        };
    }

    fn measured(&mut self, header: Header, kb: u64) {
        self.known.entry(header).or_default().imported_kb = Some(kb);
    }

    /// The import of `worker` is there, and took so much.
    pub fn imported(&mut self, worker: usize, kb: u64) {
        if let Some(w) = self.workers.get_mut(&worker) {
            w.imported_kb = Some(kb);
            let header = w.header.clone();
            self.measured(header, kb);
        }
    }

    /// The same of the process of `file`'s own.
    pub fn imported_alone(&mut self, file: usize, kb: u64) {
        if let Some(its) = self.alone.get_mut(&file) {
            *its = Some(kb);
        }
        if let Some(header) = self.header_of(file).cloned() {
            self.measured(header, kb);
        }
    }

    /// The worker begins with the file.
    pub fn begins(&mut self, worker: usize, file: usize) {
        if let Some(w) = self.workers.get_mut(&worker)
            && let Some(is_begun) = w.files.get_mut(&file)
        {
            *is_begun = true;
            w.has_begun = true;
        }
    }

    /// The worker has checked the file: whether its answer counts, or has to wait for the worker's answer to a question ([`Queue::is_still_so`]). `None`: this isn't the worker's file any more.
    pub fn is_checked(&mut self, worker: usize, file: usize) -> Option<bool> {
        let came = self.came(file);
        let w = self.workers.get_mut(&worker)?;
        w.files.remove(&file)?;
        let counts = came <= w.is_so_at;
        match counts {
            true => _ = self.files.remove(&file),
            false => _ = w.checked.insert(file),
        }
        Some(counts)
    }

    /// The import of `worker` was still what's on the disk when it was asked: the files whose answers count now.
    pub fn is_still_so(&mut self, worker: usize) -> Vec<usize> {
        let Some(w) = self.workers.get_mut(&worker) else {
            return vec![];
        };
        w.is_so_at = w.asked.take().unwrap_or(w.is_so_at);
        let counts = |file: &usize| {
            self.files
                .get(file)
                .is_none_or(|(_, came)| *came <= w.is_so_at)
        };
        let now: Vec<usize> = w.checked.extract_if(.., |file| counts(file)).collect();
        now.iter().for_each(|file| _ = self.files.remove(file));
        now
    }

    /// The file has left the worker, for a process of its own.
    pub fn leaves(&mut self, worker: usize, file: usize) {
        let w = self.workers.get_mut(&worker);
        if w.is_some_and(|w| w.files.remove(&file).is_some()) {
            self.waits_alone.insert(file);
        }
    }

    /// The import of `worker` isn't what's on the disk any more: it gets no more files, and what it finds for those that came after it was last known to be goes for nothing. They need another one.
    pub fn is_stale(&mut self, worker: usize) {
        self.takes_no_more(worker);
        let Some(w) = self.workers.get_mut(&worker) else {
            return;
        };
        w.asked = None;
        // (it has been of use, whatever it has begun with: its header can be shared)
        w.has_begun = true;
        let is_late = |file: &usize| {
            self.files
                .get(file)
                .is_some_and(|(_, came)| *came > w.is_so_at)
        };
        let mut late: Vec<usize> = w.checked.extract_if(.., |file| is_late(file)).collect();
        late.extend(
            w.files
                .extract_if(.., |file, _| is_late(file))
                .map(|(file, _)| file),
        );
        for file in late {
            self.waits(file);
        }
    }

    /// The worker gets no more files: it ends once nobody waits for anything of it.
    pub fn takes_no_more(&mut self, worker: usize) {
        if let Some(w) = self.workers.get(&worker)
            && let Some(its) = self.headers.get_mut(&w.header)
        {
            its.worker.take_if(|its| *its == worker);
            if its.worker.is_none() && its.waits.is_empty() {
                self.headers.remove(&w.header);
            }
        }
    }

    /// The worker is gone. Each file that it had begun with, and hasn't an answer that counts, has a process of its own next, and the others share one again; where it had begun with none, each has
    /// its own: the header leaves what files can't share.
    pub fn ended(&mut self, worker: usize) {
        self.takes_no_more(worker);
        let Some(w) = self.workers.remove(&worker) else {
            return;
        };
        if !w.has_begun && !w.files.is_empty() {
            let its = self.headers.remove(&w.header);
            self.waits_alone.extend(its.unwrap_or_default().waits);
            self.known.entry(w.header).or_default().is_apart = true;
        }
        self.waits_alone.extend(w.checked);
        for (file, is_begun) in w.files {
            match is_begun {
                true => _ = self.waits_alone.insert(file),
                false => self.waits(file),
            }
        }
    }

    /// The file has its answer from a process of its own.
    pub fn was_alone(&mut self, file: usize) -> bool {
        self.alone.remove(&file).is_some() && self.files.remove(&file).is_some()
    }

    // ---- What's next ----------------------------------------------------------------------------------------------------------------------------------

    /// How many files have a place.
    fn at_work(&self) -> usize {
        let with_workers: usize = self.workers.values().map(|w| w.files.len()).sum();
        with_workers + self.alone.len()
    }

    /// Whether every file has its answer and none comes any more, and no process is there.
    pub fn is_over(&self) -> bool {
        !self.is_open && self.files.is_empty() && self.workers.is_empty()
    }

    /// What the import of `header` takes, where somebody has said it.
    fn known(&self, header: Option<&Header>) -> Option<u64> {
        self.known.get(header?)?.imported_kb
    }

    fn header_of(&self, file: usize) -> Option<&Header> {
        self.files.get(&file)?.0.as_ref()
    }

    /// Whether there's room for one more process, for a file with this header; always where there's no other. One whose import nobody has measured yet is taken to need all there is: it's the only
    /// one then, and nobody starts beside it, until its import is there. (Mathlib's from a pack are about 4.5 GB.)
    fn room(&self, header: Option<&Header>) -> Room {
        if self.workers.is_empty() && self.alone.is_empty() {
            return Room::Yes;
        }
        let of_workers = (self.workers.values())
            .map(|w| (w.imported_kb.or(self.known(Some(&w.header))), w.files.len()));
        let of_alone = (self.alone.iter())
            .map(|(file, its)| (its.or_else(|| self.known(self.header_of(*file))), 1));
        let mut all: Vec<(Option<u64>, usize)> = of_workers.chain(of_alone).collect();
        // (who has no file isn't on the way to say anything)
        let is_under_way = all.iter().any(|(kb, files)| kb.is_none() && *files > 0);
        all.push((self.known(header), 1));
        let its = |(kb, files): (Option<u64>, usize)| {
            kb.map_or(self.room_kb.saturating_add(1), |kb| (self.needs)(kb, files))
        };
        let needs = all.into_iter().map(its).fold(0, u64::saturating_add);
        match needs <= self.room_kb {
            true => Room::Yes,
            false if is_under_way => Room::NotYet,
            false => Room::No,
        }
    }

    /// The worker without a file, of those that get more, that was given one the longest ago.
    fn longest_unused(&self) -> Option<usize> {
        let kept = self.headers.values().filter_map(|its| its.worker);
        let idle = kept.filter(|w| self.workers[w].is_idle());
        // order: no two were given one at the same time
        idle.min_by_key(|w| self.workers[w].used)
    }

    /// The first file that needs a process, and whether it goes before all others. Of the headers that need a worker it's of one: of a list the one with the most files, which goes first and takes all
    /// places, so that the small ones fill what's left; and as long as more may come the one that came first, or a header with ever new files would hold up another for good.
    fn first_new(&self) -> Option<(bool, New)> {
        let first = |its: &Its| its.waits.first().copied();
        let needs_one = |(_, its): &(&Header, &Its)| its.worker.is_none();
        let goes_first = |(_, its): &(&Header, &Its)| {
            let files = if self.is_open { 0 } else { its.waits.len() };
            (files, std::cmp::Reverse(first(its)))
        };
        // order: no file has two headers
        let header = self.headers.iter().filter(needs_one).max_by_key(goes_first);
        let header = header.and_then(|(h, its)| Some((first(its)?, h.clone())));
        match (self.waits_alone.first(), header) {
            (Some(&alone), Some((file, _))) if self.is_open && alone < file => {
                Some((false, New::Alone(alone)))
            }
            (_, Some((file, header))) => Some((!self.is_open, New::Worker(file, header))),
            (alone, None) => alone.map(|file| (false, New::Alone(*file))),
        }
    }

    /// The first file whose header a worker has, and that one.
    fn first_given(&self) -> Option<(usize, usize)> {
        let its = |its: &Its| Some((its.waits.first().copied()?, its.worker?));
        self.headers.values().filter_map(its).min()
    }

    /// What's to be done now, which counts as done from here on; `None` until something happens.
    pub fn next(&mut self) -> Option<Does> {
        // (nobody needs a worker any more that gets no files: whose header no file has that waits, and none that comes; or whose import isn't what's on the disk)
        let is_needed = |its: &Its| self.is_open || !its.waits.is_empty();
        let gets_more = |n: &usize, w: &Worker| {
            let its = self.headers.get(&w.header);
            its.is_some_and(|its| its.worker == Some(*n) && is_needed(its))
        };
        let unneeded = |(n, w): &(&usize, &Worker)| w.is_idle() && !w.ends && !gets_more(n, w);
        if let Some(worker) = self.workers.iter().find(unneeded).map(|(n, _)| *n) {
            return Some(self.ends(worker));
        }
        let is_late = |file: &usize, w: &Worker| self.came(*file) > w.is_so_at;
        let asks = |(_, w): &(&usize, &Worker)| {
            let mut its = w.files.keys().chain(&w.checked);
            w.imported_kb.is_some() && w.asked.is_none() && its.any(|file| is_late(file, w))
        };
        if let Some(worker) = self.workers.iter().find(asks).map(|(n, _)| *n) {
            let now = self.tick();
            self.workers
                .entry(worker)
                .and_modify(|w| w.asked = Some(now));
            return Some(Does::Asks { worker });
        }
        if self.at_work() >= self.places {
            return None;
        }
        let given = self.first_given();
        let Some((goes_first, new)) = self.first_new() else {
            return given.map(|(file, worker)| self.gives(worker, file));
        };
        let (file, header) = match &new {
            New::Alone(file) => (*file, self.header_of(*file)),
            New::Worker(file, header) => (*file, Some(header)),
        };
        let room = self.room(header);
        if room == Room::No {
            self.waits_since.get_or_insert(self.now);
        }
        // (who waits for room gets it, though ever new files come for the workers that are there)
        let is_held_up = |file| {
            self.waits_since
                .is_some_and(|since| self.came(file) > since)
        };
        match (given.filter(|(file, _)| !is_held_up(*file)), room) {
            (Some((other, worker)), Room::Yes) if !goes_first && other < file => {
                Some(self.gives(worker, other))
            }
            (_, Room::Yes) => {
                self.waits_since = None;
                Some(match new {
                    New::Alone(file) => self.goes_alone(file),
                    New::Worker(file, header) => self.starts(file, header),
                })
            }
            (Some((other, worker)), _) => Some(self.gives(worker, other)),
            (None, Room::NotYet) => None,
            // (one that's kept for later makes room for one that's needed now)
            (None, Room::No) => self.longest_unused().map(|worker| self.ends(worker)),
        }
    }

    fn ends(&mut self, worker: usize) -> Does {
        self.takes_no_more(worker);
        self.workers.entry(worker).and_modify(|w| w.ends = true);
        Does::Ends { worker }
    }

    /// When the file came.
    fn came(&self, file: usize) -> u64 {
        self.files.get(&file).map_or(self.now, |(_, came)| *came)
    }

    fn goes_alone(&mut self, file: usize) -> Does {
        self.waits_alone.remove(&file);
        self.alone.insert(file, None);
        // (as many threads as each of those that are at work now can have)
        let threads = (self.places / self.at_work()).max(1);
        Does::Alone { file, threads }
    }

    fn gives(&mut self, worker: usize, file: usize) -> Does {
        let now = self.tick();
        if let Some(w) = self.workers.get_mut(&worker) {
            if let Some(its) = self.headers.get_mut(&w.header) {
                its.waits.remove(&file);
            }
            w.files.insert(file, false);
            w.used = now;
        }
        Does::Gives { worker, file }
    }

    /// A process for the file, whose header no worker has: one that takes others as well, unless it's the only one there will be.
    fn starts(&mut self, file: usize, header: Header) -> Does {
        let now = self.tick();
        let its = self.headers.entry(header.clone()).or_default();
        its.waits.remove(&file);
        if !self.is_open && its.waits.is_empty() {
            return self.goes_alone(file);
        }
        self.started += 1;
        let worker = self.started;
        its.worker = Some(worker);
        let w = Worker {
            header,
            imported_kb: None,
            files: BTreeMap::from([(file, false)]),
            checked: BTreeSet::new(),
            has_begun: false,
            is_so_at: now,
            asked: None,
            used: now,
            ends: false,
        };
        self.workers.insert(worker, w);
        Does::Starts { worker, file }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A process with an import of `kb` takes that, and 1 for each file.
    fn needs(kb: u64, files: usize) -> u64 {
        kb + files as u64
    }

    fn header(h: &str) -> Option<Header> {
        Some(h.into())
    }

    /// The worker has checked the file, and its answer counts.
    fn answered(q: &mut Queue, worker: usize, file: usize) -> bool {
        q.is_checked(worker, file) == Some(true)
    }

    fn all(q: &mut Queue) -> Vec<Does> {
        std::iter::from_fn(|| q.next()).collect()
    }

    fn list(places: usize, headers: &[&str]) -> Queue {
        let mut q = Queue::new(places, true, 1000, needs);
        for (i, h) in headers.iter().enumerate() {
            q.comes(i, header(h));
        }
        q.no_more_come();
        q
    }

    /// spec 033 FR2: files that import the same have one worker, which is given as many as there are places; then it ends.
    #[test]
    fn files_that_import_the_same_share_a_worker() {
        let mut q = list(2, &["a", "a", "a"]);
        let gives = |file| Does::Gives { worker: 1, file };
        let first = Does::Starts { worker: 1, file: 0 };
        assert_eq!(all(&mut q), [first, gives(1)]);
        q.imported(1, 100);
        q.begins(1, 0);
        q.begins(1, 1);
        assert!(all(&mut q).is_empty());
        assert_eq!(q.is_checked(1, 1), Some(true));
        assert_eq!(q.is_checked(1, 1), None, "once");
        assert_eq!(all(&mut q), [gives(2)]);
        q.begins(1, 2);
        assert!(answered(&mut q, 1, 0) && !q.is_over());
        assert!(answered(&mut q, 1, 2));
        assert_eq!(all(&mut q), [Does::Ends { worker: 1 }]);
        q.ended(1);
        assert!(q.is_over());
    }

    /// spec 033 FR2, FR6: a worker that goes down leaves what it had begun with to processes of their own, and the rest to another worker; one that has begun with nothing has a header that can't be
    /// shared.
    #[test]
    fn what_a_worker_leaves_goes_on() {
        let mut q = list(3, &["a", "a", "a", "a"]);
        assert_eq!(all(&mut q).len(), 3);
        q.imported(1, 100);
        q.begins(1, 0);
        q.begins(1, 1);
        assert!(answered(&mut q, 1, 1));
        q.ended(1);
        let next = all(&mut q);
        assert_eq!(next[0], Does::Starts { worker: 2, file: 2 });
        assert!(matches!(next[1], Does::Alone { file: 0, .. }), "{next:?}");
        assert_eq!(next.len(), 3);
        // (this one can't share the import after all)
        q.ended(2);
        assert!(q.was_alone(0));
        let next = all(&mut q);
        let is_alone = |d: &Does| matches!(d, Does::Alone { .. });
        assert!(next.len() == 2 && next.iter().all(is_alone), "{next:?}");
        assert!(q.was_alone(2) && q.was_alone(3) && q.is_over());
    }

    /// spec 033 FR2: the only file of its header has a process of its own from the start, and so has each where none may share one, or nobody can read its header.
    #[test]
    fn who_has_nobody_to_share_with_is_alone() {
        let alone = |file, threads| Some(Does::Alone { file, threads });
        let mut q = list(4, &["a", "b"]);
        assert_eq!(q.next(), alone(0, 4));

        let mut q = Queue::new(4, false, 1000, needs);
        q.comes(0, header("a"));
        q.comes(1, header("a"));
        assert_eq!(q.next(), alone(0, 4));
        q.imported_alone(0, 100);
        assert_eq!(q.next(), alone(1, 2));

        let mut q = Queue::new(4, true, 1000, needs);
        q.comes(0, None);
        assert_eq!(q.next(), alone(0, 4));
    }

    /// spec 033 FR15, DEC-6: a stream's worker is kept for the files that come later. It begins with them at once, and is asked beside that whether its import is still what's on the disk: a yes counts
    /// for the files that had come by the question, and one that comes later needs the next one.
    #[test]
    fn a_worker_is_kept_and_asked_for_what_came_later() {
        let mut q = Queue::new(8, true, 1000, needs);
        q.comes(0, header("a"));
        assert_eq!(all(&mut q), [Does::Starts { worker: 1, file: 0 }]);
        q.imported(1, 100);
        q.begins(1, 0);
        assert!(answered(&mut q, 1, 0) && all(&mut q).is_empty(), "it stays");
        let (gives, asks) = (
            |file| Does::Gives { worker: 1, file },
            || Does::Asks { worker: 1 },
        );
        q.comes(1, header("a"));
        q.comes(2, header("a"));
        assert_eq!(all(&mut q), [gives(1), asks(), gives(2)]);
        q.begins(1, 1);
        assert_eq!(q.is_checked(1, 1), Some(false), "nobody knows yet");
        q.comes(3, header("a"));
        assert_eq!(all(&mut q), [gives(3)], "one question at a time");
        assert_eq!(q.is_still_so(1), [1]);
        assert_eq!(q.is_checked(1, 2), Some(true));
        assert_eq!(q.is_checked(1, 3), Some(false), "it came later");
        assert_eq!(all(&mut q), [asks()]);
        assert_eq!(q.is_still_so(1), [3]);
        assert!(all(&mut q).is_empty() && !q.is_over());
        q.no_more_come();
        assert_eq!(all(&mut q), [Does::Ends { worker: 1 }]);
    }

    /// spec 033 FR7: a worker that something stays behind in gets no more files, answers those that it has, and ends; the others have a new one.
    #[test]
    fn a_worker_that_something_stays_behind_in_gets_no_more() {
        let mut q = list(2, &["a", "a", "a", "a"]);
        assert_eq!(all(&mut q).len(), 2);
        q.imported(1, 100);
        q.takes_no_more(1);
        assert!(answered(&mut q, 1, 0));
        assert_eq!(all(&mut q), [Does::Starts { worker: 2, file: 2 }]);
        assert!(answered(&mut q, 1, 1));
        let gives = Does::Gives { worker: 2, file: 3 };
        assert_eq!(all(&mut q), [Does::Ends { worker: 1 }, gives]);
    }

    /// spec 033 FR15: what a worker finds whose import isn't what's on the disk any more goes for nothing, but for the files that had come before it was: another one checks them, which needs no
    /// question.
    #[test]
    fn what_an_old_import_says_does_not_count() {
        let mut q = Queue::new(8, true, 1000, needs);
        q.comes(0, header("a"));
        assert_eq!(all(&mut q), [Does::Starts { worker: 1, file: 0 }]);
        q.imported(1, 100);
        q.comes(1, header("a"));
        q.comes(2, header("a"));
        assert_eq!(all(&mut q).len(), 3);
        assert_eq!(q.is_checked(1, 1), Some(false));
        q.is_stale(1);
        let next = all(&mut q);
        let gives = Does::Gives { worker: 2, file: 2 };
        assert_eq!(next, [Does::Starts { worker: 2, file: 1 }, gives]);
        assert_eq!(q.is_checked(1, 2), None, "the old one's answer");
        assert_eq!(
            q.is_checked(1, 0),
            Some(true),
            "it began with what was there"
        );
        assert_eq!(all(&mut q), [Does::Ends { worker: 1 }]);
        q.ended(1);
        q.imported(2, 100);
        assert!(answered(&mut q, 2, 1) && answered(&mut q, 2, 2));
        assert!(all(&mut q).is_empty());
    }

    /// spec 033 FR2: a process whose import nobody has measured is the only one there is, until that import is there. One whose header somebody has measured begins beside others, as long as there's room.
    #[test]
    fn a_header_that_nobody_has_measured_starts_alone() {
        let mut q = list(16, &["a", "b", "c"]);
        let alone = |file| Does::Alone { file, threads: 16 };
        assert_eq!(all(&mut q), [alone(0)]);
        q.imported_alone(0, 10);
        assert!(all(&mut q).is_empty(), "how much would `b` need?");
        assert!(q.was_alone(0));
        assert_eq!(all(&mut q), [alone(1)]);

        // (three files that leave their worker, each for a process of its own: that one's import was measured)
        let mut q = list(16, &["a", "a", "a"]);
        assert_eq!(all(&mut q).len(), 3);
        q.imported(1, 300);
        for file in 0..3 {
            q.begins(1, file);
            q.leaves(1, file);
        }
        assert_eq!(all(&mut q)[..1], [Does::Ends { worker: 1 }]);
        q.ended(1);
        let begins = |does: &Does| matches!(does, Does::Alone { .. });
        assert_eq!(all(&mut q).iter().filter(|does| begins(does)).count(), 1);
    }

    /// spec 033 FR15: a worker that has no file and has said nothing holds up nobody: its first one couldn't be read, and left.
    #[test]
    fn a_worker_without_a_file_holds_up_nobody() {
        let mut q = Queue::new(2, true, 1000, needs);
        q.comes(0, header("a"));
        assert_eq!(all(&mut q), [Does::Starts { worker: 1, file: 0 }]);
        q.leaves(1, 0);
        assert_eq!(all(&mut q), [Does::Ends { worker: 1 }]);
        q.ended(1);
        assert!(matches!(all(&mut q)[..], [Does::Alone { file: 0, .. }]));
    }

    /// spec 033 FR15: workers that are only kept make room where there's none, the longest unused first.
    #[test]
    fn a_kept_worker_makes_room() {
        let mut q = Queue::new(8, true, 1000, needs);
        let checks = |q: &mut Queue, worker: usize, file: usize| {
            q.imported(worker, 300);
            q.begins(worker, file);
            assert!(answered(q, worker, file));
        };
        q.comes(0, header("a"));
        assert_eq!(all(&mut q), [Does::Starts { worker: 1, file: 0 }]);
        q.comes(1, header("b"));
        assert!(all(&mut q).is_empty(), "nobody has measured `b`");
        checks(&mut q, 1, 0);
        assert_eq!(all(&mut q), [Does::Ends { worker: 1 }]);
        q.ended(1);
        assert_eq!(all(&mut q), [Does::Starts { worker: 2, file: 1 }]);
        checks(&mut q, 2, 1);
        // (`a` was measured, and has room beside `b`)
        q.comes(2, header("a"));
        assert_eq!(all(&mut q), [Does::Starts { worker: 3, file: 2 }]);
        checks(&mut q, 3, 2);
        q.comes(3, header("c"));
        assert_eq!(
            all(&mut q),
            [Does::Ends { worker: 2 }, Does::Ends { worker: 3 }]
        );
        q.ended(2);
        assert!(all(&mut q).is_empty());
        q.ended(3);
        assert_eq!(all(&mut q), [Does::Starts { worker: 4, file: 3 }]);
    }

    /// spec 033 FR15: who waits for room gets it, though a stream has ever new files for the worker that's there; and that one has what had come before, so that two headers on a machine that has room
    /// for one don't take turns with each file.
    #[test]
    fn who_waits_for_room_gets_it() {
        let mut q = Queue::new(1, true, 500, needs);
        q.comes(0, header("a"));
        assert_eq!(all(&mut q), [Does::Starts { worker: 1, file: 0 }]);
        q.imported(1, 400);
        q.comes(1, header("b"));
        for file in 2..5 {
            q.comes(file, header("a"));
        }
        let mut given = vec![];
        for (file, more) in [(0, 5), (2, 6), (3, 7), (4, 8)] {
            q.begins(1, file);
            assert!(q.is_checked(1, file).is_some());
            let mut next = all(&mut q);
            // (its import is what's on the disk, whenever it's asked)
            q.is_still_so(1);
            next.extend(all(&mut q));
            q.comes(more, header("a"));
            let is_usual = |does: &Does| matches!(does, Does::Gives { .. } | Does::Asks { .. });
            given.extend(next.into_iter().filter(|does| !is_usual(does)));
        }
        assert_eq!(
            given,
            [Does::Ends { worker: 1 }],
            "its four, and none that came since"
        );
        q.ended(1);
        assert_eq!(all(&mut q), [Does::Starts { worker: 2, file: 1 }]);
    }

    /// spec 033 FR2: the header with the most files has its worker first, and all places. The others are measured one after another once it's through.
    #[test]
    fn the_largest_begins_first() {
        let mut q = list(3, &["a", "b", "b", "b", "b", "c"]);
        assert_eq!(all(&mut q)[0], Does::Starts { worker: 1, file: 1 });
        assert_eq!(q.at_work(), 3);
        q.imported(1, 100);
        for (file, next) in [(1, 4), (2, 0), (3, 0)] {
            q.begins(1, file);
            assert!(answered(&mut q, 1, file));
            let gives = |file| Does::Gives { worker: 1, file };
            let next = Some(next).filter(|file| *file > 0).map(gives);
            assert_eq!(all(&mut q), Vec::from_iter(next));
        }
        q.begins(1, 4);
        assert!(answered(&mut q, 1, 4));
        assert_eq!(all(&mut q), [Does::Ends { worker: 1 }]);
        q.ended(1);
        assert_eq!(
            all(&mut q),
            [Does::Alone {
                file: 0,
                threads: 3
            }]
        );
    }

    /// A worker as the test below has it: which of the disk's versions it has imported, the files that it's at work on, begun or not, and those that it has checked; whether it's asked, and whether
    /// it was told to end.
    #[derive(Default)]
    struct There {
        version: usize,
        has_imported: bool,
        files: BTreeMap<usize, bool>,
        asked: bool,
        /// What it has seen since, which the command hears later.
        saw: Option<bool>,
        ends: bool,
    }

    /// spec 033 FR2, FR15: whatever happens, in whatever order, each file has one answer, by what was on the disk at some time after it came, and nothing stands still while one has none.
    #[test]
    fn every_file_has_one_answer() {
        for seed in 1..600u64 {
            let mut random = slean_base::random::Random::new(seed);
            let mut chance = move |n: usize| random.below(n);
            let room = 300 + 100 * chance(8) as u64;
            let mut q = Queue::new(1 + chance(5), chance(8) > 0, room, needs);
            let n = 25;
            // (which version was there as each file came, and which its answer is by)
            let (mut disk, mut came, mut answers) = (0, vec![], vec![vec![]; n]);
            let mut workers: BTreeMap<usize, There> = BTreeMap::new();
            let mut alone: Vec<usize> = vec![];
            for step in 0.. {
                assert!(step < 5000, "seed {seed}: it doesn't end");
                while let Some(does) = q.next() {
                    match does {
                        Does::Starts { worker, file } => {
                            let its = There {
                                version: disk,
                                files: BTreeMap::from([(file, false)]),
                                ..There::default()
                            };
                            assert!(workers.insert(worker, its).is_none());
                        }
                        Does::Gives { worker, file } => {
                            let its = workers.get_mut(&worker).expect("it's there");
                            assert!(!its.ends && its.files.insert(file, false).is_none());
                        }
                        Does::Asks { worker } => {
                            let its = workers.get_mut(&worker).expect("it's there");
                            assert!(its.has_imported && !std::mem::replace(&mut its.asked, true));
                        }
                        Does::Alone { file, .. } => alone.push(file),
                        Does::Ends { worker } => {
                            let its = workers.get_mut(&worker).expect("it's there");
                            assert!(!std::mem::replace(&mut its.ends, true));
                        }
                    }
                }
                // (what a worker still does with an import that isn't on the disk any more goes for nothing, and holds no place)
                assert!(q.at_work() <= q.places, "seed {seed}");
                // (nobody has anything to do, so nothing will happen by itself: then no file may wait. A worker that goes down by chance later would hide it.)
                let is_idle = |its: &There| !its.ends && !its.asked && its.files.is_empty();
                let nobody = alone.is_empty() && workers.values().all(is_idle);
                assert!(
                    !nobody || q.files.is_empty(),
                    "seed {seed}: it stands still"
                );
                if chance(10) == 0 {
                    disk += 1;
                }
                if came.len() < n && (chance(3) > 0 || (workers.is_empty() && alone.is_empty())) {
                    let header = ["a", "b", "c"].get(chance(4)).and_then(|h| header(h));
                    q.comes(came.len(), header);
                    came.push(disk);
                    if came.len() == n {
                        q.no_more_come();
                    }
                    continue;
                }
                if q.is_over() {
                    break;
                }
                if !alone.is_empty() && chance(2) == 0 {
                    let file = alone.swap_remove(chance(alone.len()));
                    q.imported_alone(file, 100);
                    if q.was_alone(file) {
                        answers[file].push(disk);
                    }
                    continue;
                }
                let at = chance(workers.len().max(1));
                let Some((&w, its)) = workers.iter_mut().nth(at) else {
                    continue;
                };
                let unbegun = its.files.iter().find(|(_, is)| !**is).map(|(f, _)| *f);
                let begun = its.files.iter().find(|(_, is)| **is).map(|(f, _)| *f);
                let goes = chance(12) == 0 || (its.ends && chance(2) == 0);
                match (chance(10), unbegun, begun) {
                    _ if goes => {
                        q.ended(w);
                        workers.remove(&w);
                    }
                    (0..5, _, _) if its.asked => match its.saw.take() {
                        None => its.saw = Some(its.version == disk),
                        Some(is_so) => {
                            its.asked = false;
                            match is_so {
                                true => {
                                    let counts = q.is_still_so(w).into_iter();
                                    counts.for_each(|file| answers[file].push(its.version));
                                }
                                false => q.is_stale(w),
                            }
                        }
                    },
                    // (also one that it hasn't begun with, before its import is there: that one's header can't be read)
                    (5, Some(f), _) | (5, _, Some(f)) => {
                        q.leaves(w, f);
                        its.files.remove(&f);
                    }
                    (0..8, Some(f), _) => {
                        its.has_imported = true;
                        q.imported(w, 100);
                        q.begins(w, f);
                        its.files.insert(f, true);
                    }
                    (_, _, Some(f)) => {
                        its.files.remove(&f);
                        if q.is_checked(w, f) == Some(true) {
                            answers[f].push(its.version);
                        }
                    }
                    _ => {}
                }
            }
            for (file, its) in answers.iter().enumerate() {
                let is_right = its.len() == 1 && its[0] >= came[file];
                assert!(
                    is_right,
                    "seed {seed}, file {file}: came at {}, {its:?}",
                    came[file]
                );
            }
        }
    }
}
