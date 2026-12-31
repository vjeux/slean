//! The region of a pack: whose terms are where, and who makes a page of them.

// Lean's objects at the addresses of a region.
#![allow(unsafe_code)]

use crate::Beside;
use crate::known::Worked;
use crate::make::{Fault, Making, Rows};
use crate::memory::{AT_ONCE, Memory, Parts, Rooms};
use crate::plan::{EXPR, LEVEL, NAME, Plan, Seg};
use crate::same::Two;
use crate::words::Words;
use slean_base::sync::Arc;
use slean_os::late::{self, Answer};
use slean_pack::format::Profile;
use slean_pack::raw::{Error, Pack};
use slean_pack::terms::TermTables;
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed, Ordering::Release, Ordering::SeqCst};

/// A pack's terms at the addresses that they have in this process: a part of the process's one memory for that ([`Memory`]). It stays for good, as whoever has an
/// address may read there at any time.
///
/// It has its objects and its texts ([`Plan`]), whole pages, and as many addresses in the mirror for the few numbers that need an object of their own ([`crate::make`]).
pub struct Region {
    rows: Rows<'static>,
    worked: Worked,
    memory: &'static Memory,
    /// Its pages, by their numbers in the memory.
    pages: Range<usize>,
    rooms: &'static Rooms,
    /// The pack's file, as a message names it.
    path: Box<str>,
}

fn regions() -> impl Iterator<Item = &'static Region> {
    let slots = Memory::there().map_or(&[][..], Memory::slots);
    // SAFETY: null, or a region that's never freed ([`Region::open`]).
    slots
        .iter()
        .filter_map(|slot| unsafe { slot.region.load(SeqCst).as_ref() })
}

/// How many ranges of pages the process has that can be read, in all its regions. To the system each is a mapping, and what's closed behind it another
/// one. (Where two threads open pages side by side at one moment, more are counted than there are, and never fewer.)
static OPEN: AtomicUsize = AtomicUsize::new(0);

/// How many ranges it may have before as many pages as can be are opened with each ([`AT_ONCE`]): with an eighth of the mappings that the system allows a
/// process (spec 010 FR93). None for tests (`SLEAN_DEBUG=terms-together`).
pub(crate) fn ranges() -> usize {
    match slean_base::debug("terms-together") {
        true => 0,
        false => slean_base::mem::most_mappings() / 16,
    }
}

/// How many are opened at once at least, of `all` at most, where there are `have` of the `may` ranges that there may be: one at first; two with half of the ranges left, four
/// with a quarter left, and so on. So no process comes to that limit.
fn at_once(all: usize, may: usize, have: usize) -> usize {
    let n = may.checked_div(may.saturating_sub(have));
    let n = n.and_then(usize::checked_ilog2);
    n.map_or(all, |n| 1 << n.min(31)).min(all)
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
    pub fn open(
        pack: &Arc<Pack>,
        path: &std::path::Path,
        beside: impl FnOnce() -> Option<Beside>,
    ) -> Result<&'static Region, &'static str> {
        if !late::may_begin() {
            return Err(
                "nobody may answer for a read of what isn't there yet: another system than Linux, a program that isn't slean's own, a library with signal handlers, or SIGSEGV blocked or ignored by whoever started the process",
            );
        }
        let no_room = "the system or a limit of the user's (ulimit -v, ulimit -f) gives no room";
        let memory = Memory::of_the_process().ok_or(no_room)?;
        if !memory.is_own() {
            return Err("another process has forked this one, and both have one memory for it");
        }
        // (a process may have thousands of modules' own files: what the import has read of one goes with the import)
        let pack: &'static Pack = match pack.profile == Profile::Package as u8 {
            true => Box::leak(Box::new(pack.clone())),
            false => Box::leak(Box::new(
                pack.again().map_err(|_| "its file can't be read")?,
            )),
        };
        let (odd, page) = (|_| "the pack is damaged", memory.page());
        let plan = Plan::of(pack, page).map_err(odd)?;
        let terms = plan.terms;
        if terms.may_have_big_numbers() {
            return Err("a name in it may have a number past 64 bits");
        }
        let [_, _, n_nats, n_mdatas, _] = terms.side_counts();
        let Beside { nats, mdatas } = beside().ok_or("the pack is damaged")?;
        if nats.len() != n_nats as usize || mdatas.len() != n_mdatas as usize {
            return Err("the pack is damaged");
        }
        let rows @ [names, levels, exprs] =
            [terms.n_names, terms.n_levels, terms.n_exprs].map(|n| n as usize);
        // (for the rows that wait while a word is worked out: an expression with its parts, a level with its, and a name with its prefixes; and where the texts are that
        // the rows of some pages refer to)
        let rooms = memory.rooms(3 * (exprs + levels) + names + AT_ONCE / 16);
        let rooms = rooms.ok_or(no_room)?;
        let len = plan.size().next_multiple_of(page);
        let (off, slot, mut tables) = memory.take(len, Worked::size(rows)).ok_or(no_room)?;
        late::made_by(late::Maker { read, all_now });
        let base = memory.base() + off;
        let region = Box::leak(Box::new(Region {
            worked: Worked::new(rows, &mut tables),
            rows: Rows {
                plan,
                base,
                mirror: base + memory.mirror(),
                never: memory.base() + memory.never(slot),
                nats,
                mdatas,
            },
            memory,
            pages: off / page..(off + len) / page,
            rooms,
            path: path.to_string_lossy().into(),
        }));
        slot.region.store(region, Release);
        // (whoever makes all that's left finds this one, or `late::goes_on` says no from now on)
        std::sync::atomic::fence(SeqCst);
        Ok(region)
    }

    /// Expression `id`, a constant's type or value, whose object is made when somebody reads it. `None`: it's to be made now, as nothing is left for later any more.
    ///
    /// (Of one that has a row below it of which no object can be made nobody can say it without a look at all that's below: that's found when it's read, and ends the
    /// process with the pack's name.)
    pub fn term(&self, id: u32) -> Result<Option<lean_obj::Obj>, Error> {
        let at = self.rows.base + self.rows.plan.expr(id)?;
        Ok(late::goes_on().then(|| {
            // SAFETY: from the first time that somebody reads there it's an object of the region, whose count is 0 and which
            // is never freed; before that `Obj` doesn't read it: whoever gets it owns nothing.
            unsafe { lean_obj::ffi::from_raw(at as *mut lean_obj::ffi::lean_object) }
        }))
    }

    /// Which constant the expression at `addr` is, by the row that it's made of: the tables of its file and the number of the constant's name there, or `Some(None)` if it's another expression. No
    /// page of it is made for that. `None` where that says nothing: it's no region's, or its row can't be read.
    pub fn constant_at(addr: usize) -> Option<Option<(&'static TermTables<'static>, u32)>> {
        let region = region_of(addr)?;
        let terms = &region.rows.plan.terms;
        // (whoever reads a damaged one is told so)
        let name = terms.constant(region.expr_at(addr)?).ok()?;
        Some(name.map(|name| (terms, name)))
    }

    /// Whose object is at `addr`, or will be: the region, and which of its expressions.
    pub(crate) fn expr_at_address(addr: usize) -> Option<(&'static Region, u32)> {
        let region = region_of(addr)?;
        Some((region, region.expr_at(addr)?))
    }

    /// The tables of its rows.
    #[inline(always)]
    pub(crate) fn tables(&self) -> &TermTables<'static> {
        &self.rows.plan.terms
    }

    /// Where the object of expression `id` is, or will be.
    #[inline(always)]
    pub(crate) fn address_of_expr(&self, id: u32) -> usize {
        self.rows.base + self.rows.plan.start(Seg::Exprs) + EXPR * id as usize
    }

    /// Where that of level `id` is, unless it's the scalar.
    #[inline(always)]
    pub(crate) fn address_of_level(&self, id: u32) -> usize {
        self.rows.base + self.rows.plan.start(Seg::Levels) + LEVEL * id as usize
    }

    /// Where that of name `id` is, unless it's the scalar.
    #[inline(always)]
    pub(crate) fn address_of_name(&self, id: u32) -> usize {
        self.rows.base + self.rows.plan.start(Seg::Names) + NAME * id as usize
    }

    /// The object of name `id`, of whom somebody has an expression that names it: so its page is there, or is made when somebody reads it.
    pub(crate) fn name_object(&self, id: u32) -> lean_obj::Obj {
        match self.rows.plan.name(id) {
            Ok(Some(at)) => {
                let at = self.rows.base + at;
                // SAFETY: as for [`Region::term`]'s: from the first time that somebody reads there it's an object of the region, whose count is 0 and
                // which is never freed.
                unsafe { lean_obj::ffi::from_raw(at as *mut lean_obj::ffi::lean_object) }
            }
            Ok(None) => lean_obj::Obj::boxed(0),
            Err(_) => unreachable!("a name that a row had"),
        }
    }

    /// The object of the metadata `id` ([`Beside`]).
    pub(crate) fn mdata(&self, id: u32) -> Option<lean_obj::Obj> {
        let at = *self.rows.mdatas.get(id as usize)?;
        // SAFETY: an object that was made for the region, and is never freed.
        Some(unsafe { lean_obj::ffi::from_raw(at as *mut lean_obj::ffi::lean_object) })
    }

    /// Which expression the object at `addr` is.
    fn expr_at(&self, addr: usize) -> Option<u32> {
        let at = addr.checked_sub(self.rows.base + self.rows.plan.start(Seg::Exprs))?;
        let id = u32::try_from(at / EXPR).ok()?;
        (at % EXPR == 0 && id < self.rows.plan.terms.n_exprs).then_some(id)
    }

    /// The pages of its objects, of its texts and of the mirror. No range that's opened at once goes over a border: whoever reads an object finds its texts and its numbers there.
    fn parts(&self) -> [Range<usize>; 3] {
        let Range { start, end } = self.pages;
        let texts = start + self.rows.plan.start(Seg::Strs) / self.memory.page();
        let far = self.far();
        [start..texts, texts..end, start + far..end + far]
    }

    /// Whether `page` is one of its own, or of these in the mirror.
    pub(crate) fn has(&self, page: usize) -> bool {
        self.parts().iter().any(|part| part.contains(&page))
    }

    /// How many pages the mirror is behind.
    fn far(&self) -> usize {
        self.memory.mirror() / self.memory.page()
    }

    /// The pages that are opened with `page`, one of `part` that can't be read yet: the largest block around it, of a power of two and [`AT_ONCE`] at most, of which more than half
    /// can be read with this one; `least` pages at least. Without those at both ends that can be read. So whoever reads page after page opens twice as many with each step, one mapping
    /// in the end, and whoever reads here and there gets the page alone.
    ///
    /// (Pages that were only opened along with another one count, too: nobody knows whether they were read. With "more than a quarter", for a day, each step opened four times as many, and five
    /// reads anywhere made all 256: a file of Mathlib's read 4,000 pages, 22,000 were made for it, and it took an eighth longer. Until Dec 29, 2026 it went by how many times pages were opened,
    /// whichever: 8,192 times one at a time, then two, four, …, 256. And before Dec 26 one at a time for 8,192 times and then 256: a file that read 31,000 pages made 704,000.)
    fn together(&self, page: usize, part: &Range<usize>, least: usize) -> Range<usize> {
        let is_closed = |page: &usize| !self.memory.words.is_open(*page);
        // (from a multiple of their number on: whoever reads at another of them makes the same ones)
        let block = |n: usize| {
            let first = part.start + (page - part.start) / n * n;
            first..(first + n).min(part.end)
        };
        let is_read_a_lot = |around: &Range<usize>| {
            let left = around.clone().filter(is_closed).count();
            2 * (around.len() - left + 1) > around.len()
        };
        let mut n = AT_ONCE / self.memory.page();
        while n > least && !is_read_a_lot(&block(n)) {
            n /= 2;
        }
        let around = block(n);
        let first = (around.start..page).find(is_closed).unwrap_or(page);
        let last = (page + 1..around.end).rev().find(is_closed).unwrap_or(page);
        first..last + 1
    }

    /// Makes `page`, on which objects lie, unless it can be read by now, and those that are opened with it ([`Region::together`]).
    fn fill(&self, page: usize, least: usize) -> Result<(), &'static str> {
        let words = &self.memory.words;
        if words.is_open(page) || (!words.take(page) && words.wait(page)) {
            return Ok(());
        }
        let [objects, texts, _] = self.parts();
        let pages = self.together(page, &objects, least);
        // (whoever reads at another of them waits for this thread, too)
        pages.clone().for_each(|page| {
            words.take(page);
        });
        let mut room = self.rooms.take().ok_or(NO_MEMORY)?;
        let Parts {
            pages: bytes,
            beside,
            numbers,
        } = room.parts();
        let bytes = &mut bytes[..pages.len() * self.memory.page()];
        let n = self.make(&pages, bytes, numbers)?;
        // The texts and the numbers first: whoever finds one's address in a page may give it to the system.
        for its in numbers[..n].chunks_exact(2) {
            for page in its[0] as usize..=its[1] as usize {
                let page = self.pages.start + page;
                if !words.is_open(page) {
                    // (hardly any name or literal has a number in the mirror)
                    let pages = match texts.contains(&page) {
                        true => self.together(page, &texts, least),
                        false => page..page + 1,
                    };
                    let bytes = &mut beside[..pages.len() * self.memory.page()];
                    self.make(&pages, bytes, &mut [])?;
                    self.open_pages(&pages, bytes)?;
                }
            }
        }
        self.open_pages(&pages, bytes)
    }

    /// Makes the bytes of `pages`, which are of one part. How many of `numbers` say then where the texts and the numbers are that they refer to ([`Rows::beside`]; only objects refer to
    /// any).
    fn make(
        &self,
        pages: &Range<usize>,
        bytes: &mut [u8],
        numbers: &mut [u32],
    ) -> Result<usize, &'static str> {
        let (page, len) = (self.memory.page(), bytes.len());
        let first = pages.start - self.pages.start;
        bytes.fill(0);
        let made = match first.checked_sub(self.far()) {
            Some(first) => self.rows.make_numbers(first * page, bytes).map(|()| 0),
            None => {
                let off = first * page;
                let making = Making {
                    rows: &self.rows,
                    worked: &self.worked,
                };
                let made = making.make(off, bytes, numbers);
                made.and_then(|()| self.rows.beside(off, len, page, numbers))
            }
        };
        made.map_err(why)
    }

    /// Lets everybody read `pages`, whose bytes these are.
    fn open_pages(&self, pages: &Range<usize>, bytes: &[u8]) -> Result<(), &'static str> {
        let off = pages.start * self.memory.page();
        if !self.memory.write(off, bytes) {
            return Err(NO_MEMORY);
        }
        if !self.memory.let_read(off, bytes.len()) {
            return Err(NO_MAPPING);
        }
        opened(&self.memory.words, pages);
        Ok(())
    }
}

const NO_MEMORY: &str = "there's no memory for its terms";
const NO_MAPPING: &str = "the process has as many mappings of memory and files as the system allows it (`vm.max_map_count`)";
const DAMAGED: &str = "it has changed since it was read, or it's damaged";

fn why(fault: Fault) -> &'static str {
    match fault {
        Fault::Damaged => DAMAGED,
        Fault::Deep => "a term of it is too deep",
    }
}

/// The region that has the address `addr`.
fn region_of(addr: usize) -> Option<&'static Region> {
    let memory = Memory::there()?;
    let (region, _) = memory.region_at(memory.offset(addr)?)?;
    Some(region)
}

/// Whether the expressions `a` and `b` are the same but for their binders' names and infos, as Lean's `Expr.eqv` says, by the rows that they're made of: no page of theirs is
/// made for it. `None` where that says nothing: one of them is no region's, or both have metadata at one place.
pub fn same(a: &lean_obj::Obj, b: &lean_obj::Obj) -> Option<bool> {
    let of = |addr| region_of(addr).and_then(|region| Some((region, region.expr_at(addr)?)));
    let ((of_a, a), (of_b, b)) = (of(a.addr())?, of(b.addr())?);
    let two = &mut Two::new(&of_a.rows.plan.terms, &of_b.rows.plan.terms);
    // (whoever reads a damaged one is told so)
    two.exprs(a, b).ok()?
}

/// How many bytes of terms the process has made by now, for tests and the import's census.
pub fn made() -> usize {
    let open = |r: &'static Region| {
        let pages = r.parts().into_iter().flatten();
        pages.filter(|&page| r.memory.words.is_open(page)).count() * r.memory.page()
    };
    regions().map(open).sum()
}

thread_local! {
    /// The page that the calling thread was told of last that it can be read now. (A word of the thread's own memory: a handler may ask for it.)
    static TOLD: core::cell::Cell<usize> = const { core::cell::Cell::new(usize::MAX) };
}

/// Somebody was stopped at `addr`, where nothing can be read, or where nobody may write. Called by the process's signal handler: it takes no lock and gets no memory
/// from the heap.
///
/// Which of the two it was no system has to say: a page that can be read stays so for good. So a thread that's stopped at the page of which it was told that last
/// hasn't read there, and it isn't answered. (Whoever writes gets there the second time at the latest.)
fn read(addr: usize) -> Answer {
    let its = || {
        let memory = Memory::there()?;
        memory.region_at(memory.offset(addr)?)
    };
    let Some((region, page)) = its() else {
        return Answer::NotOurs;
    };
    let Some(page) = page else {
        return Answer::Ends(&region.path, "it has a term that isn't one");
    };
    // (nobody has an address on one of its texts or numbers that isn't there: they're there before the objects that refer to them)
    if TOLD.get() == page || !region.parts()[0].contains(&page) {
        return Answer::NotOurs;
    }
    let (told, answer) = match region.fill(page, region.at_once()) {
        Ok(()) => (page, Answer::Ready),
        // (the thread may go on, where only its session ends)
        Err(what) => (usize::MAX, Answer::Ends(&region.path, what)),
    };
    TOLD.set(told);
    answer
}

/// Makes all that's left in every region: whoever has an address finds what's there from then on without a signal.
fn all_now() {
    regions().for_each(Region::finish);
}

impl Region {
    /// How many pages are opened at once now, at least.
    fn at_once(&self) -> usize {
        at_once(
            AT_ONCE / self.memory.page(),
            self.memory.ranges,
            OPEN.load(Relaxed),
        )
    }

    /// Makes all pages that objects lie on, on several threads, and what these refer to.
    fn finish(&self) {
        let page = self.memory.page();
        let (at_once, [objects, ..]) = (AT_ONCE / page, self.parts());
        // (a range that's opened at once, `Region::together`, is one thread's)
        slean_base::desks::each(objects.len().div_ceil(at_once), |i| {
            let first = objects.start + i * at_once;
            let end = (first + at_once).min(objects.end);
            // (each page is asked for: some may have been read before)
            for at in first..end {
                if self.fill(at, at_once).is_err() {
                    // (whoever reads there is told why, and ends)
                    let at = (self.memory.base() + at * page) as *const u8;
                    // SAFETY: a page of the region's, where the process's handler answers.
                    unsafe { at.read_volatile() };
                }
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    /// The region of a pack of two of Lean's modules, for a process that a test has started for it.
    fn region(dir: &Path) -> &'static Region {
        region_of_modules(dir, [["Init", "Prelude"], ["Init", "Core"]]).unwrap()
    }

    fn region_of_modules<const N: usize>(
        dir: &Path,
        modules: [[&str; 2]; N],
    ) -> Option<&'static Region> {
        std::fs::create_dir_all(dir).unwrap();
        let lib = slean_test_env::stock_lean().unwrap().join("lib/lean");
        let packs = modules.map(|[a, b]| {
            let olean = lib.join(a).join(b).with_extension("olean");
            let image = slean_olean::image::Image::open_module(&olean).unwrap();
            let name: slean_base::names::Name =
                slean_base::names::printed(&format!("{a}.{b}")).collect();
            let pack = slean_pack::adapter::module_pack(&name, &image, None, Vec::new()).unwrap();
            Pack::of_bytes(pack).unwrap()
        });
        let path = dir.join(slean_pack::install::CORE);
        std::fs::write(&path, slean_pack::merge::package_of(packs).unwrap()).unwrap();
        let pack = slean_pack::install::open(&path).unwrap();
        // (the test asks no other thread to read: no handler is needed)
        late::in_sleans_own_program();
        late::handled_by(late::Handler {
            in_place: || true,
            take_back: || (),
        });
        let pages = std::env::var("PAGES_OF").ok().and_then(|n| n.parse().ok());
        crate::memory::with_pages_of(pages.unwrap_or(4096).max(slean_os::page_size()));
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
        Region::open(&pack, &path, beside).ok()
    }

    /// spec 017 FR83: once nothing may be left for later every page is made that anything lies on, whichever were read before.
    #[test]
    fn nothing_is_left_once_all_is_made() {
        for child in ["child_makes_all", "child_makes_the_rest"] {
            in_a_process(child);
        }
    }

    /// spec 017 FR83: an address in the memory that nobody was given is no region's: whoever reads there by mistake isn't answered, and crashes as anywhere else.
    #[test]
    fn an_address_that_nobody_was_given_is_no_regions() {
        in_a_process("child_reads_where_nothing_is");
    }

    #[test]
    #[ignore = "an_address_that_nobody_was_given_is_no_regions starts it"]
    fn child_reads_where_nothing_is() {
        let (r, dir) = region_in("nowhere");
        std::fs::remove_dir_all(dir).unwrap();
        let (memory, size) = (r.memory, r.memory.page());
        let [objects, texts, mirror] = r.parts();
        assert_eq!((objects.start, objects.end), (0, texts.start));
        let last = memory.len() / size - 1;
        // (behind the region, behind its mirror, and beside the page that nobody can ever read)
        for page in [texts.end, mirror.start - 1, mirror.end, last - 1] {
            for at in [0, 8, size - 1] {
                let answer = read(memory.base() + page * size + at);
                assert_eq!(answer, Answer::NotOurs, "page {page}");
            }
        }
        for page in [objects.start, objects.end - 1] {
            assert_eq!(
                read(memory.base() + page * size),
                Answer::Ready,
                "page {page}"
            );
        }
        // (a text or a number that no object refers to which somebody could have read)
        let closed = |part: &Range<usize>| part.clone().rfind(|&page| !memory.words.is_open(page));
        for page in [closed(&texts).unwrap(), closed(&mirror).unwrap()] {
            assert_eq!(
                read(memory.base() + page * size),
                Answer::NotOurs,
                "page {page}"
            );
        }
        assert!(matches!(read(r.rows.never), Answer::Ends(..)));
        assert_eq!(r.rows.never, memory.base() + last * size);
    }

    /// spec 017 FR83: a process that came out of another one by a `fork`, and goes on, has one memory with that one, and each gives out addresses by itself. So it has no region of its own: what
    /// the other one reads stays what it is, and each still reads what's left in the regions that both have.
    #[test]
    fn two_processes_do_not_write_into_one_memory() {
        in_a_process("child_forks_and_goes_on");
    }

    #[test]
    #[ignore = "two_processes_do_not_write_into_one_memory starts it"]
    fn child_forks_and_goes_on() {
        let (both, dir) = region_in("forks");
        let mut ends = [[0; 2]; 2];
        // SAFETY: room for two pipes of the test's own.
        ends.iter_mut()
            .for_each(|ends| assert_eq!(unsafe { libc::pipe(ends.as_mut_ptr()) }, 0));
        // SAFETY: a byte into a pipe of the test's own.
        let tell =
            |to: [i32; 2]| assert_eq!(unsafe { libc::write(to[1], c"x".as_ptr().cast(), 1) }, 1);
        // SAFETY: a byte out of one.
        let hear = |of: [i32; 2]| {
            assert_eq!(
                unsafe { libc::read(of[0], [0u8; 1].as_mut_ptr().cast(), 1) },
                1
            )
        };
        let of = |m: [&str; 2]| region_of_modules(&dir.join(m[1]), [m]);
        let page_of = |r: &'static Region, page: usize| {
            r.fill(page, 1).unwrap();
            let at = (r.memory.base() + page * r.memory.page()) as *const u8;
            // SAFETY: a page that can be read, and that nobody writes.
            unsafe { core::slice::from_raw_parts(at, r.memory.page()) }
        };
        let last = both.parts()[0].end - 1;
        // SAFETY: the new process goes on with this test alone, and ends here.
        if unsafe { libc::fork() } == 0 {
            hear(ends[0]);
            // (whatever it has, it's made and read)
            let own = of(["Init", "Core"]).map(|r| page_of(r, r.parts()[0].start)[0]);
            let its = page_of(both, last).iter().any(|&b| b != 0);
            tell(ends[1]);
            // SAFETY: as said.
            unsafe { libc::_exit(i32::from(own.is_some() || !its)) };
        }
        let r = of(["Init", "Prelude"]).expect("the process that made the memory has its regions");
        let page = page_of(r, r.parts()[0].start);
        let before = page.to_vec();
        tell(ends[0]);
        hear(ends[1]);
        let mut how = 0;
        // SAFETY: the one child of this process.
        unsafe { libc::wait(&mut how) };
        assert_eq!(page, before, "another process has written there");
        assert_eq!(
            how, 0,
            "the other one has a region of its own, or nothing of the one that both have"
        );
        assert!(page_of(both, last).iter().any(|&b| b != 0));
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// The test `child` of this file, in a process of its own: a process has its regions for good.
    fn in_a_process(child: &str) {
        let test = format!("region::tests::{child}");
        // (with the system's pages, and as if it gave such as other machines have)
        for pages in ["4096", "16384", "65536"] {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args([&test, "--exact", "--ignored", "--nocapture"])
                .env("PAGES_OF", pages)
                .output()
                .unwrap();
            let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "{child}, pages of {pages:?}: {said}");
        }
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
        let parts = r.parts();
        let pages = parts[0].clone();
        let by_words = || {
            let is_open = |page: usize| r.memory.words.is_open(page);
            let begins = |page: &usize| is_open(*page) && (*page == 0 || !is_open(page - 1));
            parts.iter().cloned().flatten().filter(begins).count()
        };
        let by_system = || {
            let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
            let ours = maps.lines().filter(|l| l.contains("slean-terms"));
            ours.filter(|l| l.contains(" r--")).count()
        };
        let mut random = slean_base::random::Random::new(26);
        let mut any = || pages.start + random.below(pages.len() as u64) as usize;
        for most in [1, 1, 2, 4, 8, 256, 16, 1] {
            let most = most.min(AT_ONCE / r.memory.page());
            for _ in 0..100 {
                r.fill(any(), most).unwrap();
            }
            let counted = OPEN.load(Relaxed);
            assert_eq!([by_words(), by_system()], [counted; 2], "{most} at once");
        }
        // (eight threads that come to the same pages)
        let last = pages.end - 1;
        let more: Vec<usize> = (0..400).map(|_| any()).collect();
        slean_base::sync::scope(|s| {
            for t in 0..8 {
                let more = &more;
                s.spawn(move || {
                    for &page in more {
                        r.fill((page + t % 4).min(last), 1 << (t % 3)).unwrap();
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
            assert_eq!(at_once(256, 4095, have), pages, "{have} of 4,095");
        }
        for (all, may) in [64, 256]
            .into_iter()
            .flat_map(|all| [0, 1, 100, 4095, 1 << 16, usize::MAX].map(|may| (all, may)))
        {
            let steps = (0..=100).map(|n| at_once(all, may, may / 100 * n));
            assert!(steps.is_sorted() && at_once(all, may, may) == all);
            assert_eq!(at_once(all, may, usize::MAX), all);
        }
    }

    /// spec 010 FR93: what's read a lot is opened by blocks. Whoever reads page after page is stopped nine times for each 256; and whoever reads one here and there gets no page beside it.
    #[test]
    fn what_is_read_a_lot_is_opened_by_blocks() {
        in_a_process("child_reads_by_blocks");
    }

    #[test]
    #[ignore = "what_is_read_a_lot_is_opened_by_blocks starts it"]
    fn child_reads_by_blocks() {
        let (r, dir) = region_in("blocks");
        std::fs::remove_dir_all(dir).unwrap();
        let (part, page) = (r.parts()[0].clone(), r.memory.page());
        let all = AT_ONCE / page;
        assert!(part.len() >= 4 * all, "{part:?}");
        let open = |pages: Range<usize>| pages.filter(|&page| r.memory.words.is_open(page)).count();
        let reads = |page_: usize| match r.memory.words.is_open(page_) {
            true => 0,
            false => {
                let answer = read(r.memory.base() + page_ * page);
                assert!(matches!(answer, Answer::Ready));
                1
            }
        };
        let first = part.start..part.start + all;
        let mut so_far = Vec::new();
        for page in first.clone() {
            if reads(page) == 1 {
                so_far.push(open(first.clone()));
            }
        }
        let twice_as_many = std::iter::successors(Some(1), |n| (n < &all).then_some(2 * n));
        assert_eq!(so_far, twice_as_many.collect::<Vec<usize>>());
        assert_eq!(open(first.clone()), all, "nothing behind it");
        assert_eq!(open(part.start..part.start + 2 * all), all);
        // (one here and there)
        let there = part.start + 2 * all..part.start + 4 * all;
        let each = 16.min(all / 2);
        let times: usize = there.clone().step_by(each).map(reads).sum();
        assert_eq!((times, open(there)), (2 * all / each, 2 * all / each));
    }

    /// spec 017 FR83: whoever answers for a page does it on the stack that a signal handler has, 64 KiB, and that has room: each page is made there, its rows' piece
    /// read, compared, unpacked and worked out, in no more than 40,000 bytes (28,336 on Dec 29, 2026, without optimisation, whatever the piece is: what's hashed
    /// is hashed 64 KiB at a time).
    #[test]
    fn a_handler_has_room_for_it() {
        in_a_process("child_reads_with_little_stack");
    }

    #[test]
    #[ignore = "a_handler_has_room_for_it starts it"]
    fn child_reads_with_little_stack() {
        let (r, dir) = region_in("stack");
        let read_page = |page: usize| {
            let answer = read(r.memory.base() + page * r.memory.page());
            assert!(matches!(answer, Answer::Ready));
        };
        let closed = |page: &usize| !r.memory.words.is_open(*page);
        let most = |page: usize| closed(&page).then(|| stack_of(|| read_page(page)));
        let most = slean_base::sync::scope(|s| {
            let all = || r.parts()[0].clone().filter_map(most).max();
            let thread = slean_base::thread::Builder::new().stack_size(1 << 20);
            thread.spawn_scoped(s, all).unwrap().join().unwrap()
        });
        std::fs::remove_dir_all(dir).unwrap();
        let most = most.unwrap();
        println!("{most} bytes of the stack");
        // (optimized it's 7,808 on ARM: less than a fourth of that would say that nothing was measured)
        assert!((2_000..40_000).contains(&most), "{most} bytes of the stack");
    }

    /// How many bytes of the stack below its caller's `f` has written to, up to 128 KiB: what isn't has the pattern still that was put there first.
    #[inline(never)]
    fn stack_of(f: impl FnOnce()) -> usize {
        const PATTERN: u64 = 0xA5A5_5A5A_A5A5_5A5A;
        // (what's nearer than this is this function's own, and counts as written to)
        const OWN: usize = 4096;
        let here = 0u64;
        let top = (&raw const here) as usize - OWN;
        let words = || (top - (128 << 10)..top).step_by(8).map(|at| at as *mut u64);
        for word in words() {
            // SAFETY: a word of this thread's stack, which has room for all of them, below what anybody uses.
            unsafe { word.write_volatile(PATTERN) };
        }
        f();
        // SAFETY: as above.
        let first = words().find(|word| unsafe { word.read_volatile() } != PATTERN);
        first.map_or(OWN, |word| top + OWN - word as usize)
    }

    /// The pages of all texts and numbers that the region's objects refer to.
    fn needs(r: &Region) -> std::collections::BTreeSet<usize> {
        let size = r.memory.page();
        let mut its = vec![0; 1 << 24];
        let n = r
            .rows
            .beside(0, r.parts()[0].len() * size, size, &mut its)
            .unwrap();
        let its = its[..n]
            .chunks_exact(2)
            .flat_map(|its| its[0] as usize..=its[1] as usize);
        its.map(|page| r.pages.start + page).collect()
    }

    /// Every `each`-th page is read, and then all is made that somebody could have an address of.
    fn makes_all(name: &str, each: usize) {
        let (r, dir) = region_in(name);
        let (objects, needed) = (r.parts()[0].clone(), needs(r));
        let read = objects.clone().skip(each).step_by(each);
        read.for_each(|page| r.fill(page, 1).unwrap());
        late::no_more();
        let closed = |page: &usize| !r.memory.words.is_open(*page);
        // (a page of texts, or of the mirror, that nothing refers to stays as it is)
        assert!(
            !needed.is_empty()
                && r.parts()[1..]
                    .iter()
                    .cloned()
                    .flatten()
                    .any(|page| closed(&page))
        );
        let left: Vec<usize> = objects.chain(needed).filter(closed).collect();
        std::fs::remove_dir_all(dir).unwrap();
        assert!(
            left.is_empty(),
            "nobody made {} pages, the first {:?}",
            left.len(),
            left.first()
        );
    }
}
