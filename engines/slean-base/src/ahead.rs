//! Things that are made ahead of whoever needs them.

use crate::desks::{self, Kind, Later};
use crate::slots::Slots;
use crate::sync::{Arc, Mutex, OnceLock, lock};
use std::ops::Deref;
use std::sync::atomic::{AtomicBool, Ordering};

/// Things with numbers, each made once by somebody who has nothing else to do ([`Kind::ahead`]), ahead of the one who needs them. What nobody has begun by the time he needs it he makes
/// himself, in his own way ([`Things::get`]), and nobody else does any more: so where nobody came ([`Things::is_any`]), all that he has is what he made. Whoever makes one may ask for others.
///
/// Once this is dropped, nobody makes any of them any more: whoever is at one is waited for.
pub struct Ahead<T: Send + Sync + 'static>(Arc<Things<T>>);

/// What [`Ahead`] has, for whoever makes one of them.
pub struct Things<T> {
    of: Slots<Thing<T>>,
    /// Those that were asked for and that nobody came for yet.
    left: Mutex<Vec<u32>>,
    /// All who came to make some, and who is to come.
    came: Mutex<Vec<Later<()>>>,
    /// Somebody was called who hasn't begun yet.
    one_comes: AtomicBool,
    /// Whether those who make them wait for each other already, at what one alone can have at a time: one more would only wait there, too.
    is_crowded: fn() -> bool,
    is_any: AtomicBool,
    is_over: AtomicBool,
}

/// How a thing is made.
type Make<T> = Box<dyn Fn(&Arc<Things<T>>) -> T + Send + Sync>;

struct Thing<T> {
    /// Once it was asked for.
    make: OnceLock<Make<T>>,
    /// Once somebody has made it, with the heartbeats that it took; `None` once who needs it has come before anybody had begun it.
    made: OnceLock<Option<(T, u64)>>,
}

impl<T> Default for Thing<T> {
    fn default() -> Thing<T> {
        Thing {
            make: OnceLock::new(),
            made: OnceLock::new(),
        }
    }
}

impl<T: Send + Sync + 'static> Ahead<T> {
    /// None yet. `is_crowded`: whether those who make them wait for each other at something that one alone can have at a time. Then nobody more comes, and who
    /// is there leaves after the thing that he's at, but for as many as don't wait there.
    pub fn new(is_crowded: fn() -> bool) -> Ahead<T> {
        Ahead(Arc::new(Things {
            of: Slots::new(),
            left: Mutex::default(),
            came: Mutex::default(),
            one_comes: AtomicBool::new(false),
            is_crowded,
            is_any: AtomicBool::new(false),
            is_over: AtomicBool::new(false),
        }))
    }

    /// Nobody makes any of them any more, after that.
    pub fn ends(&self) {
        self.0.is_over.store(true, Ordering::Release);
        // (who's at one can have called somebody else: that's noted before he's done)
        loop {
            let came = std::mem::take(&mut *lock(&self.0.came));
            if came.is_empty() {
                return;
            }
            for one in came {
                one.gives_up();
            }
        }
    }
}

impl<T: Send + Sync + 'static> Deref for Ahead<T> {
    type Target = Arc<Things<T>>;

    fn deref(&self) -> &Arc<Things<T>> {
        &self.0
    }
}

impl<T: Send + Sync + 'static> Drop for Ahead<T> {
    fn drop(&mut self) {
        self.ends();
    }
}

impl<T: Send + Sync + 'static> Things<T> {
    /// Asks for thing `n`, which `make` makes, if nobody has yet, nor has come to need it, and there's somebody for it: who is free, or comes for those that were asked for before. Of
    /// those that nobody has begun, the one that was asked for last is begun first.
    pub fn asks(
        self: &Arc<Self>,
        n: u32,
        make: impl Fn(&Arc<Things<T>>) -> T + Send + Sync + 'static,
    ) {
        let comes = || !lock(&self.left).is_empty() || desks::is_anybody_free();
        let thing = self.of.slot(n);
        let is_known = thing.make.get().is_some() || thing.made.get().is_some();
        if is_known || self.is_over() || !comes() {
            return;
        }
        let mut is_first = false;
        thing.make.get_or_init(|| {
            is_first = true;
            Box::new(make)
        });
        if is_first {
            lock(&self.left).push(n);
            self.calls_one();
        }
    }

    /// Whether one was begun by somebody who had come for that. If not, [`Things::get`] has given nothing (proofs/WalkOfAnImport.lean: `nobody_helped`).
    pub fn is_any(&self) -> bool {
        self.is_any.load(Ordering::Acquire)
    }

    /// Thing `n`, if somebody who had come for that has made it, or is at it, who's waited for; and if it `is_wanted`. Whoever takes it is charged for what it took. `None`: he makes it
    /// himself. (Not by what was asked for: whoever makes one for another knows nothing of what that one has by then. A walk over files that took them so had an old file under a new one that
    /// goes by it, and thought that it had asked for each itself. md-block, Dec 29, 2026.)
    pub fn get(&self, n: u32, is_wanted: impl FnOnce(&T) -> bool) -> Option<&T> {
        let made = self.of.get(n)?.made.get_or_init(|| None);
        let (thing, took) = made.as_ref()?;
        is_wanted(thing).then(|| {
            desks::is_charged_for(*took);
            thing
        })
    }

    /// Makes thing `n`, for the one who needs it, if he hasn't come yet.
    fn makes(self: &Arc<Self>, n: u32) {
        let thing = self.of.slot(n);
        let make = thing.make.get().expect("it was asked for");
        thing.made.get_or_init(|| {
            self.is_any.store(true, Ordering::Release);
            Some(desks::heartbeats_of(|| make(self)))
        });
    }

    /// One more comes, if somebody is free, something is left for him, and nobody waits for the others already. (One at a time: he calls the next one.)
    fn calls_one(self: &Arc<Self>) {
        let is_wanted =
            || !(self.is_crowded)() && desks::is_anybody_free() && !lock(&self.left).is_empty();
        let nobody_comes = !self.one_comes.load(Ordering::Relaxed);
        if nobody_comes
            && !self.is_over()
            && is_wanted()
            && !self.one_comes.swap(true, Ordering::Relaxed)
        {
            let all = self.clone();
            let one = desks::later(Kind::default().ahead(), move || all.makes_some());
            lock(&self.came).push(one);
        }
    }

    fn makes_some(self: &Arc<Self>) {
        self.one_comes.store(false, Ordering::Relaxed);
        while !self.is_over() {
            let Some(n) = lock(&self.left).pop() else {
                return;
            };
            self.calls_one();
            self.makes(n);
            if (self.is_crowded)() {
                return;
            }
        }
    }

    fn is_over(&self) -> bool {
        self.is_over.load(Ordering::Acquire)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, AtomicUsize};

    /// Things that ask for one another as modules import one another: thing `n` for `2 n + 1` and `2 n + 2`, for some that come before it (so that there are circles), and
    /// for one that all others ask for, too.
    struct Graph {
        /// Who needs them.
        whose: std::thread::ThreadId,
        many: u32,
        times: Vec<AtomicUsize>,
        at_it: AtomicUsize,
        is_over: AtomicBool,
        too_late: AtomicBool,
    }

    impl Graph {
        fn new(many: u32) -> Arc<Graph> {
            Arc::new(Graph {
                whose: std::thread::current().id(),
                many,
                times: (0..many).map(|_| AtomicUsize::new(0)).collect(),
                at_it: AtomicUsize::new(0),
                is_over: AtomicBool::new(false),
                too_late: AtomicBool::new(false),
            })
        }

        fn below(&self, n: u32) -> impl Iterator<Item = u32> + use<> {
            let many = self.many;
            let all = [2 * n + 1, 2 * n + 2, n / 3, many - 1];
            all.into_iter().filter(move |m| *m < many)
        }

        fn makes(self: &Arc<Graph>, n: u32, all: &Arc<Things<u32>>) -> u32 {
            self.at_it.fetch_add(1, Ordering::SeqCst);
            self.times[n as usize].fetch_add(1, Ordering::SeqCst);
            self.asks(n, all);
            (0..n % 7 * 100).for_each(|_| std::hint::spin_loop());
            let is_over = self.is_over.load(Ordering::SeqCst);
            self.too_late.fetch_or(is_over, Ordering::SeqCst);
            self.at_it.fetch_sub(1, Ordering::SeqCst);
            n * n
        }

        /// Asks for what's below `n`.
        fn asks(self: &Arc<Graph>, n: u32, all: &Arc<Things<u32>>) {
            for m in self.below(n) {
                let its = self.clone();
                all.asks(m, move |all| {
                    assert_ne!(
                        std::thread::current().id(),
                        its.whose,
                        "he makes it in his way"
                    );
                    its.makes(m, all)
                });
            }
        }

        /// Goes through what's below `n` that isn't in `seen`, depth first, until `left` are done, as an import's walk does: takes what was made, or makes it.
        fn goes(
            self: &Arc<Graph>,
            n: u32,
            all: &Arc<Things<u32>>,
            seen: &mut [bool],
            left: &mut u32,
        ) {
            self.asks(n, all);
            for m in self.below(n) {
                if *left == 0 || std::mem::replace(&mut seen[m as usize], true) {
                    continue;
                }
                *left -= 1;
                let made = all.get(m, |_| true).copied();
                assert!(made.is_none() || all.is_any(), "somebody came for it");
                assert_eq!(made.unwrap_or_else(|| self.makes(m, all)), m * m);
                self.goes(m, all, seen, left);
            }
        }
    }

    /// Two times of three.
    fn now_and_then() -> bool {
        static TIMES: AtomicU32 = AtomicU32::new(0);
        !TIMES.fetch_add(1, Ordering::Relaxed).is_multiple_of(3)
    }

    /// spec 017 FR28, spec 003 FR17: each is made by one, whoever comes to it first: who needs it in his own way, and waits for one that another is at. Once the end has come, wherever
    /// that is, nobody is at one, and nobody begins one. It's so however often those who make them wait for each other.
    #[test]
    fn each_is_made_once_and_none_after_the_end() {
        crate::concurrency::set_budget(crate::concurrency::budget().max(4));
        let crowded: [fn() -> bool; 4] = [|| false, now_and_then, || true, || false];
        for round in 0..4000u32 {
            let many = 3 + round % 97;
            let graph = Graph::new(many);
            let ahead = Ahead::new(crowded[round as usize % 4]);
            // (it ends after all of them, after some, or at once)
            let mut left = [many, round % many, 0][round as usize % 3];
            let mut seen = vec![false; many as usize];
            seen[0] = true;
            graph.goes(0, &ahead, &mut seen, &mut left);
            drop(ahead);
            graph.is_over.store(true, Ordering::SeqCst);
            assert_eq!(graph.at_it.load(Ordering::SeqCst), 0, "{round}");
            let mut times = graph.times.iter().map(|n| n.load(Ordering::SeqCst));
            assert!(times.all(|n| n <= 1), "round {round}: twice");
            std::thread::yield_now();
            let too_late = graph.too_late.load(Ordering::SeqCst);
            assert!(!too_late, "round {round}: one was begun after the end");
        }
    }

    /// spec 017 FR28: whoever needs them comes to the last one that was asked for next, so that's begun first. Where those who make them wait for each other nobody comes, and who's
    /// there leaves after one. Else somebody comes, without anybody needing one. Whoever takes one is charged for the heartbeats that it took, and nobody else. What nobody has begun by the
    /// time that it's needed isn't made here, and not by anybody else afterwards.
    #[test]
    fn the_last_one_is_begun_first_and_nobody_stays_to_wait() {
        // (in a process of its own: it goes by who is free)
        let alone = crate::env::SLEAN_INTERNAL_TEST_ALONE;
        if !alone.is_set() {
            let me = "ahead::tests::the_last_one_is_begun_first_and_nobody_stays_to_wait";
            let mut c = std::process::Command::new(std::env::current_exe().unwrap());
            c.args(["--exact", me, "--nocapture", "--test-threads=1"]);
            let out = c.env(alone.name, "1").output().unwrap();
            let said = [out.stdout, out.stderr].map(|o| String::from_utf8_lossy(&o).into_owned());
            let is_right = out.status.success() && said[0].contains("running 1 test");
            assert!(is_right, "{}", said.concat());
            return;
        }
        crate::concurrency::set_budget(4);
        thread_local!(static BEATS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) });
        desks::counts_heartbeats(|| BEATS.get(), |n| BEATS.set(n));
        let order = Arc::new(Mutex::new(Vec::new()));
        let asks = |ahead: &Ahead<()>| {
            for n in [5, 9, 7] {
                let order = order.clone();
                ahead.asks(n, move |_| {
                    BEATS.set(BEATS.get() + 10);
                    lock(&order).push(n)
                });
            }
        };
        static IS_CROWDED: AtomicBool = AtomicBool::new(true);
        let ahead = Ahead::new(|| IS_CROWDED.load(Ordering::SeqCst));
        asks(&ahead);
        assert!(lock(&ahead.came).is_empty(), "nobody was called");
        assert!(!ahead.is_any());
        for made in [&[7][..], &[7, 9]] {
            ahead.makes_some();
            assert_eq!(*lock(&order), made);
        }
        assert!(ahead.is_any() && BEATS.get() == 0);
        assert!(ahead.get(6, |_| true).is_none(), "nobody asked for it");
        assert!(ahead.get(5, |_| true).is_none(), "nobody has begun it");
        ahead.makes_some();
        assert_eq!(
            std::mem::take(&mut *lock(&order)),
            [7, 9],
            "nor does so now"
        );
        assert!(ahead.get(7, |_| false).is_none() && BEATS.get() == 0);
        assert!(ahead.get(9, |_| true).is_some() && BEATS.get() == 10);
        // (nobody came at all)
        let ahead = Ahead::new(|| IS_CROWDED.load(Ordering::SeqCst));
        asks(&ahead);
        assert!([5, 7, 9].iter().all(|&n| ahead.get(n, |_| true).is_none()));
        assert!(!ahead.is_any() && lock(&order).is_empty() && BEATS.get() == 10);
        IS_CROWDED.store(false, Ordering::SeqCst);
        let ahead = Ahead::new(|| IS_CROWDED.load(Ordering::SeqCst));
        asks(&ahead);
        while lock(&order).len() < 3 {
            std::thread::yield_now();
        }
        assert!(!lock(&ahead.came).is_empty());
    }
}
