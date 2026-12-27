//! The region of a pack: whose terms are where, and who makes a page of them.

// Lean's objects at the addresses of a region.
#![allow(unsafe_code)]

use crate::Beside;
use crate::make::{self, Fault, Rows};
use crate::memory::{Memory, PAGE, Parts, Rooms};
use crate::plan::{Plan, SEGS, Seg};
use crate::version::{Compared, Not};
use crate::words::Words;
use slean_base::sync::Arc;
use slean_base::sync::OnceLock;
use slean_olean::file::Told;
use slean_os::late::{self, Answer};
use slean_pack::raw::{Error, Pack};
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed, Ordering::SeqCst};

/// A pack's terms at the addresses that they have in this process. It stays for good, as whoever has an address may read
/// there at any time.
pub struct Region {
    rows: Rows<'static>,
    memory: Memory,
    words: Words,
    rooms: Rooms,
    file: Compared,
    pack: &'static Pack,
    /// The pack's file, as a message names it.
    path: Box<str>,
    /// [`ranges`].
    ranges: usize,
}

/// How many regions a process has at most.
const MOST: usize = 1024;

static REGIONS: [OnceLock<&'static Region>; MOST] = [const { OnceLock::new() }; MOST];
static TAKEN: AtomicUsize = AtomicUsize::new(0);

fn regions() -> impl Iterator<Item = &'static Region> {
    let taken = TAKEN.load(SeqCst).min(MOST);
    REGIONS[..taken].iter().filter_map(|r| r.get().copied())
}

/// How many ranges of pages the process has that can be read, in all its regions. To the system each is a mapping, and what's closed behind it another
/// one. (Where two threads open pages side by side at one moment, more are counted than there are, and never fewer.)
static OPEN: AtomicUsize = AtomicUsize::new(0);

/// How many times pages were opened, one or some together.
static OPENED: AtomicUsize = AtomicUsize::new(0);

/// How many ranges it may have before each page is opened with [`TOGETHER`] around it: with an eighth of the mappings that the system allows a
/// process (spec 010 FR93). None for tests (`SLEAN_DEBUG=terms-together`).
fn ranges() -> usize {
    match slean_base::debug("terms-together") {
        true => 0,
        false => slean_base::mem::most_mappings() / 16,
    }
}

/// How many pages are opened at once at most.
pub(crate) const TOGETHER: usize = 256;

/// From so many times on that pages were opened, more are opened at once.
const OFTEN: usize = 8192;

/// How many are opened at once where there are `have` of the `may` ranges that there may be, and pages were opened `opened` times: one at first; two with
/// half of the ranges left, four with a quarter left, and so on; and two from [`OFTEN`] times on, four from twice as many, and so on, however many
/// mappings the system allows. What's gained by the first is that no process comes to that limit, by the second that one that reads much takes few steps
/// for it.
///
/// (Until Dec 26, 2026 it was one for 8,192 times, and then all: a file that read 11,000 pages of Mathlib's made 163,000, and one that read 31,000 made
/// 704,000. For a day it was by the ranges alone: `exact?` read 477,000 pages one by one on machines that allow 67 million mappings.)
fn at_once(may: usize, have: usize, opened: usize) -> usize {
    let by_ranges = may.checked_div(may.saturating_sub(have));
    let by_ranges = by_ranges.and_then(usize::checked_ilog2);
    let by_ranges = by_ranges.map_or(TOGETHER, |n| 1 << n.min(31));
    let by_times = (opened / OFTEN).checked_ilog2();
    let by_times = by_times.map_or(1, |n| 2 << n.min(30));
    TOGETHER.min(by_ranges.max(by_times))
}

/// Says in `words` of `pages`, which the system has let everybody read, that they can be read, and counts what ranges there are by now ([`OPEN`]).
fn opened(words: &Words, pages: &Range<usize>) {
    // (counted before anybody finds them open, so that there are never fewer ranges by the count than there are)
    OPEN.fetch_add(pages.len(), Relaxed);
    let mut fewer = 0;
    for page in pages.clone() {
        let beside = [page.checked_sub(1), Some(page + 1)].into_iter().flatten();
        let beside = beside.filter(|&page| page < words.len() && words.is_open(page));
        let beside = beside.count();
        fewer += match words.open(page) {
            true => beside,
            false => 1,
        };
    }
    OPEN.fetch_sub(fewer, Relaxed);
}

impl Region {
    /// The region of `pack`, whose file is at `path`. The error says why its terms are made at the import instead: here, or in
    /// this process.
    ///
    /// Only for a package's pack: a module's own is written in place by Lake, and there's one for each of a project's modules.
    pub fn open(
        pack: &Arc<Pack>,
        path: &std::path::Path,
        beside: impl FnOnce() -> Option<Beside>,
    ) -> Result<&'static Region, &'static str> {
        let Some(file) = pack.file() else {
            return Err("it isn't a package's pack");
        };
        if file.told() != Told::All && !anywhere() {
            return Err(
                "the kernel doesn't tell of every change to its file: another file system than ext4, XFS or btrfs, another user's file, or one written this moment",
            );
        }
        if !late::may_begin() {
            return Err(
                "nobody may answer for a read of what isn't there yet: another system than Linux on x86-64, a program that isn't slean's own, a library with signal handlers, or SIGSEGV blocked or ignored by whoever started the process",
            );
        }
        let odd = |_| "the pack is damaged";
        let pack: &'static Pack = Box::leak(Box::new(pack.clone()));
        let plan = Plan::of(pack).map_err(odd)?;
        let terms = plan.terms;
        if terms.may_have_big_numbers() {
            return Err("a name in it may have a number past 64 bits");
        }
        let no_room = "the system or a limit of the user's (ulimit -v, ulimit -f) gives no room";
        let memory = Memory::new(plan.size()).ok_or(no_room)?;
        let rows = [terms.n_names, terms.n_exprs].map(|n| n as usize);
        let compared = Compared::new(file.clone(), anywhere(), rows).ok_or(no_room)?;
        let words = Words::new(memory.len() / PAGE).ok_or(no_room)?;
        // (for the rows that wait while a word is worked out: an expression with its parts, and a name with its prefixes)
        let rooms = Rooms::new(3 * rows[1] + rows[0] + TOGETHER * PAGE).ok_or(no_room)?;
        let levels = make::level_words(&plan).map_err(odd)?;
        let [_, _, n_nats, n_mdatas, _] = terms.side_counts();
        let digit = |id| {
            terms
                .nat(id)
                .map(|n| n.limbs().first().copied().unwrap_or(0))
        };
        let digits = (0..n_nats)
            .map(digit)
            .collect::<Result<_, _>>()
            .map_err(odd)?;
        let Beside { nats, mdatas } = beside().ok_or("the pack is damaged")?;
        if nats.len() != n_nats as usize || mdatas.len() != n_mdatas as usize {
            return Err("the pack is damaged");
        }
        // (all that was read of the file until here is of the bytes that it was compared with)
        if !compared.is_as_opened() {
            return Err("its file is being changed");
        }
        late::made_by(late::Maker { read, all_now });
        let slot = REGIONS.get(TAKEN.fetch_add(1, SeqCst));
        let slot = slot.ok_or("too many packs are open")?;
        let region: &'static Region = Box::leak(Box::new(Region {
            words,
            rooms,
            rows: Rows {
                plan,
                base: memory.base(),
                nats,
                mdatas,
                digits,
                levels,
            },
            memory,
            file: compared,
            pack,
            path: path.to_string_lossy().into(),
            // (asked here: a signal handler can't read the environment)
            ranges: ranges(),
        }));
        let _ = slot.set(region);
        // (whoever makes all that's left finds this one, or `late::goes_on` says no from now on)
        std::sync::atomic::fence(SeqCst);
        Ok(region)
    }

    /// Expression `id`, a constant's type or value, whose object is made when somebody reads it. `None`: it's to be made now, as there's no
    /// object of it (whoever makes it says why), or as nothing is left for later any more.
    pub fn term(&self, id: u32) -> Result<Option<lean_obj::Obj>, Error> {
        let at = self.rows.plan.expr(id)?;
        if self.is_odd(id) {
            return Ok(None);
        }
        Ok(late::goes_on().then(|| {
            let at = self.memory.base() + at;
            // SAFETY: from the first time that somebody reads there it's an object of the region, whose count is 0 and which
            // is never freed; before that `Obj` doesn't read it: whoever gets it owns nothing.
            unsafe { lean_obj::ffi::from_raw(at as *mut lean_obj::ffi::lean_object) }
        }))
    }

    /// Whether no object can be made of expression `id` itself. (Of one that has such a one below it nobody can say it without
    /// a look at all that's below: that is found when it's read, and ends the process with the pack's name.)
    fn is_odd(&self, id: u32) -> bool {
        use slean_base::term_data::expr_bvar;
        let view = self.rows.plan.terms.expr(id);
        !matches!(view, Ok(v) if !matches!(v, slean_term::ExprView::BVar(i) if expr_bvar(i.into()).is_err()))
    }

    /// The pages that are opened with `page`, which can't be read yet: `most` of its stretch, it among them, without those at both ends that can be
    /// read.
    fn together(&self, page: usize, most: usize) -> Range<usize> {
        let stretch = self.rows.plan.stretch(self.rows.plan.seg_of(page * PAGE));
        // (from a multiple of their number on: whoever reads at another of them makes the same ones)
        let first = page / most * most;
        let around = first.max(stretch.start / PAGE)..(first + most).min(stretch.end / PAGE);
        let is_closed = |page: &usize| !self.words.is_open(*page);
        let first = (around.start..page).find(is_closed).unwrap_or(page);
        let last = (page + 1..around.end).rev().find(is_closed).unwrap_or(page);
        first..last + 1
    }

    /// Makes `page`, unless it can be read by now, and those that are opened with it ([`Region::together`]).
    fn fill(&self, page: usize, most: usize) -> Result<(), &'static str> {
        if self.words.is_open(page) || (!self.words.take(page) && self.words.wait(page)) {
            return Ok(());
        }
        if self.rows.plan.seg_of(page * PAGE) == Seg::Never {
            return Err("it has a term that isn't one");
        }
        let pages = self.together(page, most);
        // (whoever reads at another of them waits for this thread, too)
        pages.clone().for_each(|page| {
            self.words.take(page);
        });
        let mut room = self.rooms.take().ok_or(NO_MEMORY)?;
        let Parts {
            pages: bytes,
            texts,
            numbers,
        } = room.parts();
        let bytes = &mut bytes[..pages.len() * PAGE];
        let n = self.make(&pages, bytes, numbers)?;
        // The texts first: whoever finds one's address in a page may give it to the system.
        // (Where they are was found with the page: the file may be another one by now.)
        for text in numbers[..n].chunks_exact(2) {
            for page in text[0] as usize..=text[1] as usize {
                if !self.words.is_open(page) {
                    let pages = self.together(page, most);
                    let bytes = &mut texts[..pages.len() * PAGE];
                    self.make(&pages, bytes, &mut [])?;
                    self.open_pages(&pages, bytes)?;
                }
            }
        }
        self.open_pages(&pages, bytes)
    }

    /// Makes the bytes of `pages`, which are of one stretch, from what the pack was compared with. How many of `numbers` say then where the
    /// texts are that they refer to ([`Rows::texts`]; a text's own pages refer to none).
    fn make(
        &self,
        pages: &Range<usize>,
        bytes: &mut [u8],
        numbers: &mut [u32],
    ) -> Result<usize, &'static str> {
        let (off, len) = (pages.start * PAGE, bytes.len());
        let made = self.file.while_same(
            |worked| {
                let making = make::Making {
                    rows: &self.rows,
                    worked,
                };
                bytes.fill(0);
                making.make(off, bytes, numbers)?;
                self.rows.texts(off, len, numbers)
            },
            || self.pack.is_still_what_it_says(),
        );
        match made {
            Ok(made) => made.map_err(why),
            Err(Not::TheSame) => Err("it has changed since it was read"),
            Err(Not::EnoughMemory) => Err(NO_MEMORY),
        }
    }

    /// Lets everybody read `pages`, whose bytes these are.
    fn open_pages(&self, pages: &Range<usize>, bytes: &[u8]) -> Result<(), &'static str> {
        let off = pages.start * PAGE;
        if !self.memory.write(off, bytes) {
            return Err(NO_MEMORY);
        }
        if !self.memory.let_read(off, bytes.len()) {
            return Err(NO_MAPPING);
        }
        OPENED.fetch_add(1, Relaxed);
        opened(&self.words, pages);
        Ok(())
    }
}

const NO_MEMORY: &str = "there's no memory for its terms";
const NO_MAPPING: &str = "the process has as many mappings of memory and files as the system allows it (`vm.max_map_count`)";
const DAMAGED: &str = "a term of it is damaged";

fn why(fault: Fault) -> &'static str {
    match fault {
        Fault::Damaged => DAMAGED,
        Fault::Deep => "a term of it is too deep",
    }
}

/// How many bytes of terms the process has made by now, for tests and the import's census.
pub fn made() -> usize {
    let open = |r: &'static Region| (0..r.words.len()).filter(|&p| r.words.is_open(p)).count();
    regions().map(open).sum::<usize>() * PAGE
}

/// `SLEAN_DEBUG=terms-late`, for tests: also on a file system that doesn't tell of every change.
fn anywhere() -> bool {
    slean_base::debug("terms-late")
}

/// Somebody read at `addr`, where nothing can be read. Called by the process's signal handler: it takes no lock and gets no memory from
/// the heap.
fn read(addr: usize) -> Answer {
    for region in regions() {
        if let Some(off) = region.memory.offset(addr) {
            let most = at_once(region.ranges, OPEN.load(Relaxed), OPENED.load(Relaxed));
            return match region.fill(off / PAGE, most) {
                Ok(()) => Answer::Ready,
                Err(what) => Answer::Ends(&region.path, what),
            };
        }
    }
    Answer::NotOurs
}

/// Makes all that's left in every region: whoever has an address finds what's there from then on without a signal.
fn all_now() {
    regions().for_each(Region::finish);
}

impl Region {
    /// Whether anything lies on `pages`, of one stretch, by what the pack was compared with. (Where the file is another one by now it's yes:
    /// whoever makes them finds that out, and says so.)
    fn has_any(&self, pages: Range<usize>) -> bool {
        let any = |_: &_| self.rows.has_any(pages.start * PAGE, pages.len() * PAGE);
        let same = || self.pack.is_still_what_it_says();
        self.file.while_same(any, same).unwrap_or(true)
    }

    /// Makes all pages that anything lies on, on as many threads as the process's budget lends.
    fn finish(&self) {
        // The texts first: the pages that refer to them find them there. One stretch after the other: no range that's opened at once
        // goes over a border.
        let others = SEGS
            .into_iter()
            .filter(|s| !matches!(s, Seg::Strs | Seg::Never));
        for seg in std::iter::once(Seg::Strs).chain(others) {
            let part = self.rows.plan.stretch(seg);
            let pages = part.start / PAGE..part.end / PAGE;
            // (a range that's opened at once, `Region::together`, is one thread's)
            let ranges = pages.start / TOGETHER..pages.end.div_ceil(TOGETHER);
            let next = AtomicUsize::new(ranges.start);
            slean_base::concurrency::spread(ranges.len(), |worker| {
                loop {
                    let range = next.fetch_add(1, Relaxed);
                    if range >= ranges.end {
                        return;
                    }
                    let first = (range * TOGETHER).max(pages.start);
                    let end = ((range + 1) * TOGETHER).min(pages.end);
                    let left = if self.has_any(first..end) {
                        first..end
                    } else {
                        end..end
                    };
                    // (each page is asked for: some may have been read before)
                    for page in left {
                        if self.fill(page, TOGETHER).is_err() {
                            // (whoever reads there is told why, and ends)
                            let at = (self.memory.base() + page * PAGE) as *const u8;
                            // SAFETY: a page of the region's, where the process's handler answers.
                            unsafe { at.read_volatile() };
                        }
                    }
                    worker.done();
                }
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    /// The region of a pack of two of Lean's modules, for a process that a test has started for it.
    fn region(dir: &Path) -> &'static Region {
        let lib = slean_test_env::stock_lean().unwrap().join("lib/lean");
        let modules = [["Init", "Prelude"], ["Init", "Core"]];
        let packs = modules.map(|[a, b]| {
            let olean = lib.join(a).join(b).with_extension("olean");
            let image = slean_olean::image::Image::open_module(&olean).unwrap();
            let name: slean_base::names::Name =
                slean_base::names::printed(&format!("{a}.{b}")).collect();
            let pack = slean_pack::adapter::module_pack(&name, &image, None, Vec::new()).unwrap();
            Pack::of_bytes(pack).unwrap()
        });
        let path = dir.join(slean_pack::install::CORE);
        let bytes = slean_pack::merge::package(&packs.iter().collect::<Vec<_>>()).unwrap();
        std::fs::write(&path, bytes).unwrap();
        let pack = slean_pack::install::open(&path).unwrap();
        // (the test asks no other thread to read: no handler is needed)
        late::in_sleans_own_program();
        late::handled_by(late::Handler {
            in_place: || true,
            take_back: || (),
        });
        let [_, _, nats, mdatas, _] = slean_pack::terms::TermTables::of(&pack)
            .unwrap()
            .side_counts();
        let none = |n: u32| vec![1; n as usize].into_boxed_slice();
        let beside = || {
            Some(Beside {
                nats: none(nats),
                mdatas: none(mdatas),
            })
        };
        Region::open(&pack, &path, beside).unwrap()
    }

    /// spec 017 FR83: once nothing may be left for later every page is made that anything lies on, whichever were read before.
    #[test]
    fn nothing_is_left_once_all_is_made() {
        for child in ["child_makes_all", "child_makes_the_rest"] {
            in_a_process(child);
        }
    }

    /// The test `child` of this file, in a process of its own: a process has its regions for good.
    fn in_a_process(child: &str) {
        let test = format!("region::tests::{child}");
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([&test, "--exact", "--ignored", "--nocapture"])
            .env("SLEAN_DEBUG", "terms-late")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{child}: {said}");
    }

    /// A [`region`], its pack in a new directory of the test's.
    fn region_in(name: &str) -> (&'static Region, std::path::PathBuf) {
        let dir = std::env::temp_dir().join(format!("slean-late-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        (region(&dir), dir)
    }

    #[test]
    #[ignore = "nothing_is_left_once_all_is_made starts it"]
    fn child_makes_all() {
        makes_all("all", usize::MAX);
    }

    #[test]
    #[ignore = "nothing_is_left_once_all_is_made starts it"]
    fn child_makes_the_rest() {
        // (the first page of each range among them)
        makes_all("rest", 64);
    }

    /// spec 010 FR93: how many ranges of pages can be read is known at each moment, whoever opens which of them, and so many mappings they are.
    #[test]
    fn open_pages_are_counted_by_their_ranges() {
        in_a_process("child_opens_pages");
    }

    #[test]
    #[ignore = "open_pages_are_counted_by_their_ranges starts it"]
    fn child_opens_pages() {
        let (r, dir) = region_in("ranges");
        let pages = 0..r.rows.plan.start(Seg::Never) / PAGE;
        let by_words = || {
            let is_open = |page: usize| r.words.is_open(page);
            let begins = |page: &usize| is_open(*page) && (*page == 0 || !is_open(page - 1));
            pages.clone().filter(begins).count()
        };
        let by_system = || {
            let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
            let ours = maps.lines().filter(|l| l.contains("slean-terms"));
            ours.filter(|l| l.contains(" r--")).count()
        };
        let mut random = slean_base::random::Random::new(26);
        let mut any = || pages.start + random.below(pages.len() as u64) as usize;
        for most in [1, 1, 2, 4, 8, 256, 16, 1] {
            for _ in 0..100 {
                r.fill(any(), most).unwrap();
            }
            let counted = OPEN.load(Relaxed);
            assert_eq!([by_words(), by_system()], [counted; 2], "{most} at once");
        }
        // (eight threads that come to the same pages)
        let more: Vec<usize> = (0..400).map(|_| any() / 4 * 4).collect();
        slean_base::sync::scope(|s| {
            for t in 0..8 {
                let more = &more;
                s.spawn(move || {
                    for &page in more {
                        r.fill(page + t % 4, 1 << (t % 3)).unwrap();
                    }
                });
            }
        });
        let (counted, there) = (OPEN.load(Relaxed), by_words());
        assert!(
            counted >= there && by_system() == there,
            "{counted} for {there}"
        );
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// spec 010 FR93: more pages are opened at once the fewer ranges are left, one at first and all with none left.
    #[test]
    fn fewer_ranges_left_are_more_pages_at_once() {
        for (have, pages) in [
            (0, 1),
            (2047, 1),
            (2048, 2),
            (3071, 2),
            (3072, 4),
            (4094, 256),
        ] {
            assert_eq!(at_once(4095, have, 0), pages, "{have} of 4,095");
        }
        for may in [0, 1, 100, 4095, 1 << 16, usize::MAX] {
            let steps = (0..=100).map(|n| at_once(may, may / 100 * n, 0));
            assert!(steps.is_sorted() && at_once(may, may, 0) == TOGETHER);
            assert_eq!(at_once(may, usize::MAX, 0), TOGETHER);
        }
    }

    /// spec 010 FR93: whoever opens pages often opens more at once, whatever the system allows: two from 8,192 times on, and twice as many for twice as
    /// many times. So whoever reads 477,000 pages, `exact?` for one, opens at most 73,333 times where all that's opened is read.
    #[test]
    fn more_times_are_more_pages_at_once() {
        for (opened, pages) in [
            (0, 1),
            (8191, 1),
            (8192, 2),
            (16_383, 2),
            (16_384, 4),
            (32_768, 8),
            (65_536, 16),
            (1 << 19, 128),
            (1 << 20, 256),
            (usize::MAX, 256),
        ] {
            assert_eq!(at_once(usize::MAX, 0, opened), pages, "{opened} times");
        }
        let (mut made, mut times) = (0, 0);
        while made < 477_000 {
            made += at_once(1 << 22, times, times);
            times += 1;
        }
        assert_eq!(times, 73_333);
        in_a_process("child_opens_pages_often");
    }

    #[test]
    #[ignore = "more_times_are_more_pages_at_once starts it"]
    fn child_opens_pages_often() {
        let (r, dir) = region_in("often");
        let part = r.rows.plan.stretch(Seg::Exprs);
        let blocks = part.start.div_ceil(TOGETHER * PAGE)..part.end / (TOGETHER * PAGE);
        let times = [0, OFTEN, 4 * OFTEN, 200 * OFTEN];
        assert!(blocks.len() >= times.len(), "{part:?}");
        for (block, opened) in blocks.zip(times) {
            let first = block * TOGETHER;
            OPENED.store(opened, Relaxed);
            assert!(matches!(
                read(r.memory.base() + first * PAGE),
                Answer::Ready
            ));
            assert!(OPENED.load(Relaxed) > opened, "it's counted");
            let open = (first..first + TOGETHER).filter(|&page| r.words.is_open(page));
            assert_eq!(open.count(), at_once(r.ranges, 0, opened), "{opened} times");
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// Every `each`-th page is read, and then all is made.
    fn makes_all(name: &str, each: usize) {
        let (r, dir) = region_in(name);
        let has_any = |page: usize| {
            r.rows.plan.seg_of(page * PAGE) != Seg::Never && r.has_any(page..page + 1)
        };
        let read = (each..r.words.len())
            .step_by(each)
            .filter(|&page| has_any(page));
        read.for_each(|page| r.fill(page, 1).unwrap());
        late::no_more();
        let left = (0..r.words.len()).filter(|&page| has_any(page) && !r.words.is_open(page));
        let left: Vec<usize> = left.collect();
        std::fs::remove_dir_all(dir).unwrap();
        assert!(
            left.is_empty(),
            "nobody made {} pages, the first {:?}",
            left.len(),
            left.first()
        );
    }
}
