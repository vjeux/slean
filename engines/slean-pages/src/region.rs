//! The region of a pack: whose terms are where, and who makes a page of them.

// Lean's objects at the addresses of a region.
#![allow(unsafe_code)]

use crate::Beside;
use crate::known::{Word, Worked};
use crate::make::{Fault, Making, Rows};
use crate::memory::{AT_ONCE, Memory, Parts, Rooms};
use crate::plan::{EXPR, LEVEL, NAME, Plan, Seg};
use crate::same::Two;
use crate::words::Words;
use lean_obj::Persistent;
use slean_base::sync::Arc;
use slean_os::late::{self, Answer};
use slean_pack::format::{Profile, Ref};
use slean_pack::raw::{Error, Key, Pack};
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
    /// Which pack it is.
    key: Key,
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
                "nobody may answer for a read of what isn't there yet: a program that isn't slean's own, a library that handles signals or exceptions, a debugger or whoever else is asked first, or the signal blocked or ignored by whoever started the process",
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
        // the rows of some pages refer to, two numbers for each: a value can have one in each of its words)
        let rooms = memory.rooms(3 * (exprs + levels) + names + AT_ONCE / 4);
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
            key: pack.key(),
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

    /// What a value of the file refers to, or an array of such: an object that's made when somebody reads it. `None`: it's to be made now, as nothing is left for later any
    /// more, or the file's values have no place here, or it's a text, which has to be there before anybody has its address.
    pub fn reference(&self, r: Ref) -> Result<Option<Persistent<lean_obj::Obj>>, Error> {
        let plan = &self.rows.plan;
        let at = match r {
            Ref::Scalar(v) => return Ok(Persistent::of(&lean_obj::Obj::boxed(v as usize))),
            Ref::Value(_) | Ref::Nat(_) if plan.values.is_none() => return Ok(None),
            Ref::Value(v) | Ref::Nat(v) => Some(plan.value(v)?),
            Ref::Name(n) => plan.name(n)?,
            Ref::Level(l) => plan.level(l)?,
            Ref::Expr(e) => Some(plan.expr(e)?),
            Ref::Str(_) => return Ok(None),
        };
        let Some(at) = at else {
            return Ok(Persistent::of(&lean_obj::Obj::boxed(0)));
        };
        Ok(late::goes_on().then(|| {
            // SAFETY: as for [`Region::term`]'s: from the first time that somebody reads there it's an object of the region, whose count is 0 and which is never freed.
            unsafe { Persistent::late((self.rows.base + at) as *mut lean_obj::ffi::lean_object) }
        }))
    }

    /// Which pack the object at `addr` is of, or will be, and which of its rows. Nothing is made for that. `None`: no region has an object there that a row of a table has (a list of levels has none, nor
    /// a literal's number or text).
    pub fn row_at(addr: usize) -> Option<(Key, Ref)> {
        let region = region_of(addr)?;
        let plan = &region.rows.plan;
        let of = || {
            if let Some(id) = region.expr_at(addr) {
                return Some(Ref::Expr(id));
            }
            if let Some(id) = region.name_at(addr) {
                return Some(Ref::Name(id));
            }
            let off = addr - region.rows.base;
            let within = |seg| {
                let its = plan.stretch(seg);
                its.contains(&off).then(|| off - its.start)
            };
            if let Some(at) = within(Seg::Levels) {
                // fits: a row's number
                return (at % LEVEL == 0).then_some(Ref::Level((at / LEVEL) as u32));
            }
            let (id, begins) = plan.values?.at(within(Seg::Values)?).ok()??;
            (begins == within(Seg::Values)?).then_some(Ref::Value(id))
        };
        Some((region.key, of()?))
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

    /// `Expr.hash` of the expression whose object is at `addr`, or will be: no page is made for it. `waits` is the caller's room for the rows that wait while a word is worked out. `None`: it's no region's, or
    /// no object can be made of it, and whoever reads it is told so.
    pub(crate) fn expr_hash(addr: usize, waits: &mut Vec<u32>) -> Option<u32> {
        let region = region_of(addr)?;
        let id = region.expr_at(addr)?;
        let word = match region.worked.exprs.get(id) {
            Word::Is(word) => word,
            Word::None => return None,
            Word::Unknown => region.worked_out(waits, |making, stack| making.word(id, stack))??,
        };
        // (its lower half)
        Some(word as u32)
    }

    /// `Name.hash` of the name whose object is at `addr`, or will be. `None` as [`Region::expr_hash`] says it.
    pub(crate) fn name_hash(addr: usize, waits: &mut Vec<u32>) -> Option<u64> {
        let region = region_of(addr)?;
        let id = region.name_at(addr)?;
        match region.worked.names.get(id) {
            Word::Is(hash) => Some(hash),
            Word::None => None,
            Word::Unknown => region.worked_out(waits, |making, stack| making.name_hash(id, stack)),
        }
    }

    /// What `f` works out of the rows in `waits`, which gets more room until it's enough. `None` where a row is damaged.
    fn worked_out<T>(
        &self,
        waits: &mut Vec<u32>,
        f: impl Fn(Making<'_, 'static>, &mut [u32]) -> Result<T, Fault>,
    ) -> Option<T> {
        // (so many are enough for any row: a room for pages has them, too)
        let terms = &self.rows.plan.terms;
        let most = 3 * (terms.n_exprs as usize + terms.n_levels as usize) + terms.n_names as usize;
        loop {
            match f(self.making(), waits) {
                Ok(its) => return Some(its),
                Err(Fault::Deep) if waits.len() < most => {
                    waits.resize((4 * waits.len()).max(1024), 0);
                }
                Err(_) => return None,
            }
        }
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

    /// Which name the object at `addr` is.
    fn name_at(&self, addr: usize) -> Option<u32> {
        let at = addr.checked_sub(self.rows.base + self.rows.plan.start(Seg::Names))?;
        let id = u32::try_from(at / NAME).ok()?;
        (at % NAME == 0 && id < self.rows.plan.terms.n_names).then_some(id)
    }

    fn making(&self) -> Making<'_, 'static> {
        Making {
            rows: &self.rows,
            worked: &self.worked,
        }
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
        let len = pages.len() * self.memory.page();
        let n = loop {
            let Parts {
                pages: bytes,
                numbers,
                ..
            } = room.parts();
            match self.make(&pages, &mut bytes[..len], numbers) {
                // (what was worked out by then is known: it goes on from there)
                Err(Fault::Deep) if room.grows() => {}
                made => break made.map_err(why)?,
            }
        };
        let Parts {
            pages: bytes,
            beside,
            numbers,
        } = room.parts();
        let bytes = &mut bytes[..len];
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
                    self.make(&pages, bytes, &mut []).map_err(why)?;
                    self.open_pages(&pages, bytes)?;
                }
            }
        }
        self.open_pages(&pages, bytes)
    }

    /// Makes the bytes of `pages`, which are of one part. How many of `numbers` say then where the texts and the numbers are that they refer to ([`Making::make`]; only objects refer to
    /// any).
    fn make(
        &self,
        pages: &Range<usize>,
        bytes: &mut [u8],
        numbers: &mut [u32],
    ) -> Result<usize, Fault> {
        let page = self.memory.page();
        let first = pages.start - self.pages.start;
        bytes.fill(0);
        match first.checked_sub(self.far()) {
            Some(first) => self.rows.make_numbers(first * page, bytes).map(|()| 0),
            None => self.making().make(first * page, bytes, page, numbers),
        }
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
const NO_MAPPING: &str = "the system gives the process no more mappings of memory and files (on Linux it has as many as `vm.max_map_count` allows)";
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
    // (the runtime, whose functions count who has an object)
    use slean_rt as _;
    use std::path::Path;

    /// The region of a pack of two of Lean's modules, for a process that a test has started for it.
    fn region(dir: &Path) -> &'static Region {
        region_of_modules(dir, [["Init", "Prelude"], ["Init", "Core"]]).unwrap()
    }

    /// The file of one of Lean's modules.
    fn pack_of([a, b]: [&str; 2]) -> Pack {
        let lib = slean_test_env::stock_lean().unwrap().join("lib/lean");
        let olean = lib.join(a).join(b).with_extension("olean");
        let image = slean_olean::image::Image::open_module(&olean).unwrap();
        let name: slean_base::names::Name =
            slean_base::names::printed(&format!("{a}.{b}")).collect();
        let pack = slean_pack::adapter::module_pack(&name, &image, None, Vec::new()).unwrap();
        Pack::of_bytes(pack).unwrap()
    }

    fn region_of_modules<const N: usize>(
        dir: &Path,
        modules: [[&str; 2]; N],
    ) -> Option<&'static Region> {
        let packs = modules.map(pack_of);
        region_of(dir, &slean_pack::merge::package_of(packs).unwrap())
    }

    /// How large a page is to be, by whoever started this process ([`in_a_process`]).
    fn pages_of() -> usize {
        let pages = std::env::var("PAGES_OF").ok().and_then(|n| n.parse().ok());
        pages.unwrap_or(4096).max(slean_os::page_size())
    }

    /// The region of the library's file `file`, which is written into the directory `dir`. `None`: it has none.
    fn region_of(dir: &Path, file: &[u8]) -> Option<&'static Region> {
        std::fs::create_dir_all(dir).unwrap();
        let path = dir.join(slean_pack::install::CORE);
        std::fs::write(&path, file).unwrap();
        let pack = slean_pack::install::open(&path).ok()?;
        // (the test asks no other thread to read: no handler is needed)
        late::in_sleans_own_program();
        late::handled_by(late::Handler {
            in_place: || true,
            take_back: || (),
        });
        crate::memory::with_pages_of(pages_of());
        let [_, _, nats, mdatas, _] = slean_pack::terms::TermTables::of(&pack).ok()?.side_counts();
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
    /// the other one reads stays what it is, and each still reads what's left in the regions that both have. (On Windows no process comes out of another one.)
    #[test]
    #[cfg(unix)]
    fn two_processes_do_not_write_into_one_memory() {
        in_a_process("child_forks_and_goes_on");
    }

    #[test]
    #[cfg(unix)]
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
        // (The files are made by then. Whoever makes one wakes slean's helper threads, of which the new process has none: macOS ends a process that wakes one of those it came out of.)
        let files = [["Init", "Core"], ["Init", "Prelude"]]
            .map(|m| slean_pack::merge::package_of([pack_of(m)]).unwrap());
        let of = |k: usize| region_of(&dir.join(["Core", "Prelude"][k]), &files[k]);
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
            let own = of(0).map(|r| page_of(r, r.parts()[0].start)[0]);
            let its = page_of(both, last).iter().any(|&b| b != 0);
            tell(ends[1]);
            // SAFETY: as said.
            unsafe { libc::_exit(i32::from(own.is_some() || !its)) };
        }
        // SAFETY: the end that the other one has, too: once that one is gone nobody has it, and whoever listens hears nothing.
        unsafe { libc::close(ends[1][1]) };
        let r = of(1).expect("the process that made the memory has its regions");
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

    /// spec 017 FR72, FR83: each row's object is told by its address, and what lies within one is none; its hash is worked out of the rows, and it's what the object says of itself once it's made. Nothing is made
    /// for either. And a value's object has the kind, the references and the scalars of its row.
    #[test]
    fn what_a_row_says_is_what_its_object_says() {
        in_a_process("child_asks_the_rows");
    }

    #[test]
    #[ignore = "what_a_row_says_is_what_its_object_says starts it"]
    fn child_asks_the_rows() {
        use lean_obj::Value as _;
        use slean_pack::format::value_kind as kinds;
        let (r, dir) = region_in("rows");
        let (terms, values) = (&r.rows.plan.terms, r.rows.plan.values.expect("values"));
        let at = |id| r.reference(id).unwrap().expect("nothing is made yet");
        let addr = |id| at(id).get().addr();
        let is = |id: Ref, size: usize| {
            let its = addr(id);
            if its & 1 == 1 {
                return;
            }
            let row = |addr| Region::row_at(addr).map(|(key, row)| (key == r.key, row));
            assert_eq!(row(its), Some((true, id)));
            for within in (8..size).step_by(8) {
                assert_eq!(row(its + within), None, "{id:?}, {within} bytes on");
            }
        };
        let hash = |id| {
            let mut hashes = crate::Hashes::default();
            match id {
                Ref::Expr(_) => hashes.expr(at(id).get()).map(u64::from),
                _ => hashes.name(at(id).get()),
            }
        };
        let exprs: Vec<_> = (0..terms.n_exprs).map(|id| hash(Ref::Expr(id))).collect();
        let names: Vec<_> = (1..terms.n_names).map(|id| hash(Ref::Name(id))).collect();
        (0..terms.n_exprs).for_each(|id| is(Ref::Expr(id), EXPR));
        (0..terms.n_names).for_each(|id| is(Ref::Name(id), NAME));
        (0..terms.n_levels).for_each(|id| is(Ref::Level(id), LEVEL));
        (0..values.len())
            .for_each(|id| is(Ref::Value(id), values.get(id).unwrap().object_length()));
        assert!(exprs.len() > 10_000 && names.len() > 1000 && values.len() > 1000);
        assert_eq!(crate::made(), 0, "nobody has looked");

        late::no_more();
        // SAFETY: an object of a region, all of which was made.
        let object = |addr: usize| unsafe {
            lean_obj::ffi::from_raw::<lean_obj::Obj>(addr as *mut lean_obj::ffi::lean_object)
        };
        let addr_of =
            |seg, each, id: u32| r.rows.base + r.rows.plan.start(seg) + each * id as usize;
        let word = |o: &lean_obj::Obj| o.ctor().expect("a term").u64(0);
        for (id, hash) in (0..).zip(exprs) {
            let its = object(addr_of(Seg::Exprs, EXPR, id));
            assert_eq!(
                hash,
                Some(word(&its) & u64::from(u32::MAX)),
                "expression {id}"
            );
        }
        for (id, hash) in (1..).zip(names) {
            let its = object(addr_of(Seg::Names, NAME, id));
            assert_eq!(hash, Some(word(&its)), "name {id}");
        }
        let mut seen = [0; 2];
        for id in 0..values.len() {
            let (row, its) = (
                values.get(id).unwrap(),
                object(r.rows.base + r.rows.plan.value(id).unwrap()),
            );
            let fields = match row.kind {
                kinds::CTOR => {
                    let c = its.ctor().expect("a constructor's");
                    let scalars: Vec<u8> = (0..c.scalar_size()).map(|i| c.u8(i)).collect();
                    assert_eq!(c.tag(), row.tag, "value {id}");
                    assert!(
                        scalars.starts_with(row.scalars) && scalars.len() < row.scalars.len() + 8
                    );
                    seen[0] += 1;
                    c.fields()
                }
                kinds::ARRAY => {
                    seen[1] += 1;
                    let its = lean_obj::LArray::<lean_obj::Obj>::cast_ref(&its);
                    assert_eq!(its.len(), row.len(), "value {id}");
                    continue;
                }
                _ => continue,
            };
            let places = row.fields().map(|to| match to.unwrap() {
                Ref::Str(s) => r.rows.base + r.rows.plan.string(s).unwrap().start,
                Ref::Scalar(v) => 2 * v as usize + 1,
                Ref::Value(v) | Ref::Nat(v) => r.rows.base + r.rows.plan.value(v).unwrap(),
                Ref::Expr(e) => addr_of(Seg::Exprs, EXPR, e),
                Ref::Name(n) => r
                    .rows
                    .plan
                    .name(n)
                    .unwrap()
                    .map_or(1, |at| r.rows.base + at),
                Ref::Level(l) => r
                    .rows
                    .plan
                    .level(l)
                    .unwrap()
                    .map_or(1, |at| r.rows.base + at),
            });
            let places: Vec<usize> = places.collect();
            let its: Vec<usize> = fields.iter().map(lean_obj::Obj::addr).collect();
            assert_eq!(its, places, "value {id}");
        }
        assert!(seen.iter().all(|n| *n > 100), "{seen:?}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// spec 017 FR72: a number is the one that an import makes, whatever digits its row has, so also where somebody has made the file up: zeros above the others are no part of it, and 0 isn't
    /// below 0. So whoever compares two by their digits is told the same by both.
    #[test]
    fn a_number_is_the_one_that_an_import_makes() {
        in_a_process("child_reads_numbers");
    }

    #[test]
    #[ignore = "a_number_is_the_one_that_an_import_makes starts it"]
    fn child_reads_numbers() {
        use slean_base::number::{Integer, Natural};
        use slean_pack::format::value_kind;
        let long = [vec![5; 700], vec![0; 700]];
        let digits: [&[u64]; 12] = [
            &[],
            &[0],
            &[0, 0],
            &[7],
            &[7, 0],
            &[7, 0, 0],
            &[0, 7],
            &[0, 7, 0],
            &[1 << 63],
            &[u64::MAX, 1],
            &long[0],
            &long.concat(),
        ];
        let numbers: Vec<_> = (0..)
            .step_by(10)
            .zip(digits.iter().flat_map(|its| [(false, its), (true, its)]))
            .collect();
        let bytes = |its: &[u64]| its.iter().flat_map(|d| d.to_le_bytes()).collect();
        let mut left = numbers.iter().peekable();
        let pack = pack_of(["Init", "Core"]);
        let file = slean_pack::form::changed::with_values(&pack, |row, one| {
            if let Some((_, (sign, its))) = left.next_if(|(at, _)| *at == row) {
                *one = (value_kind::NAT, u8::from(*sign), Vec::new(), bytes(its));
            }
        });
        let dir = std::env::temp_dir().join(format!("slean-late-numbers-{}", std::process::id()));
        let r = region_of(&dir, &file.unwrap()).unwrap();
        late::no_more();
        for (row, (sign, its)) in numbers {
            let number = Integer::new(sign, Natural::from_limbs(its.to_vec()));
            let import = lean_obj::Nat::imported_object(&number);
            // SAFETY: two numbers' objects: a header, how many digits there are, where these lie, and the digits.
            let of = |o: usize| unsafe {
                let [head, n, at] = *(o as *const [u64; 3]);
                let digits = core::slice::from_raw_parts(at as *const u64, n as u32 as usize);
                // (who has it is another matter)
                (head >> 32, n, digits.to_vec())
            };
            let here = r.rows.base + r.rows.plan.value(row).unwrap();
            let o: &lean_obj::Obj = lean_obj::Value::as_obj(&import);
            assert_eq!(of(here), of(o.addr()), "{sign} {} digits", its.len());
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// spec 017 FR83: what's in a part of a region follows from the file and from where the part lies, whoever asks for which part first: each word by itself is the one that's there where all is made
    /// at once, also where nothing but the end of an object lies in the part, its scalars or a number's digits. And whoever asks for each word by itself is told of the same texts and numbers that
    /// these refer to.
    #[test]
    fn a_word_by_itself_is_the_one_that_all_have() {
        in_a_process("child_makes_word_by_word");
    }

    #[test]
    #[ignore = "a_word_by_itself_is_the_one_that_all_have starts it"]
    fn child_makes_word_by_word() {
        let mut numbers = vec![0; 1 << 22];
        let mut is_right = |r: &Region, of: &str| {
            let (making, all, page) = (r.making(), r.rows.plan.size(), r.memory.page());
            let mut pages = [(); 2].map(|()| std::collections::BTreeSet::new());
            let mut make = |off, bytes: &mut [u8], which: usize| {
                let n = making.make(off, bytes, page, &mut numbers).unwrap();
                pages[which].extend(numbers[..n].chunks_exact(2).map(|its| [its[0], its[1]]));
            };
            let mut words = vec![[0; 8]; all / 8];
            // (the last one first: of what it's made of nobody has made anything)
            for (k, word) in words.iter_mut().enumerate().rev() {
                make(8 * k, word, 0);
            }
            let mut whole = vec![0; all];
            make(0, &mut whole, 1);
            let other = (0..)
                .zip(words.iter().zip(whole.as_chunks::<8>().0))
                .find(|(_, (word, all))| word != all);
            assert_eq!(other, None, "{of}: the word with this number");
            let pages = pages.map(|its| {
                let each = its.iter().flat_map(|its| its[0] as usize..=its[1] as usize);
                each.map(|page| r.pages.start + page)
                    .collect::<std::collections::BTreeSet<_>>()
            });
            assert!(pages == [needs(r), needs(r)], "{of}: what's beside it");
            all
        };
        let dir = std::env::temp_dir().join(format!("slean-late-words-{}", std::process::id()));
        for rows in 1..=48 {
            let r = region_of(&dir.join(rows.to_string()), &values_of_all_kinds(rows)).unwrap();
            assert_eq!(r.rows.plan.values.unwrap().len(), rows);
            is_right(r, &format!("{rows} values"));
        }
        std::fs::remove_dir_all(dir).unwrap();
        let (r, dir) = region_in("words");
        assert!(is_right(r, "two modules") > 1 << 20);
        std::fs::remove_dir_all(dir).unwrap();
        // (and whoever makes a row's object leaves the word that's found without one: here all are made from the first one on, and there each was worked out by itself)
        let (other, dir) = region_in("words-left");
        let terms = &other.rows.plan.terms;
        let (all, page) = (
            other.parts()[0].len() * other.memory.page(),
            other.memory.page(),
        );
        let made = other
            .making()
            .make(0, &mut vec![0; all], page, &mut numbers);
        assert!(made.unwrap() > 0);
        for (rows, which) in [
            (terms.n_names, "name"),
            (terms.n_levels, "level"),
            (terms.n_exprs, "expression"),
        ] {
            let of = |r: &'static Region| match which {
                "name" => &r.worked.names,
                "level" => &r.worked.levels,
                _ => &r.worked.exprs,
            };
            let differs = (0..rows).find(|&row| of(r).get(row) != of(other).get(row));
            assert_eq!(differs, None, "the word of the {which} with this number");
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// The file of `rows` values, each with other references, and words of scalars behind them or a number's digits.
    fn values_of_all_kinds(rows: u32) -> Vec<u8> {
        use slean_pack::format::{Ref, value_kind as kinds};
        let value = |row: u32| {
            let refs = (0..row % 35).map(|k| Ref::Scalar(u64::from(row + 100 * k)));
            let words = vec![u64::from(row) + 1; row as usize % 4 + 1];
            let bytes = words.iter().flat_map(|word| word.to_le_bytes()).collect();
            match row % 5 {
                1 => (kinds::NAT, (row % 2) as u8, Vec::new(), bytes),
                2 => (kinds::ARRAY, 0, refs.collect(), Vec::new()),
                _ => (kinds::CTOR, 0, refs.collect(), bytes),
            }
        };
        let by_hand = slean_pack::form::changed::ByHand {
            values: (0..rows).map(value).collect(),
            ..Default::default()
        };
        by_hand.file(|_| ()).unwrap().0
    }

    /// spec 017 FR83: a file whose rows somebody has changed, its checksums right again, is refused, or each part of its region is made or an error. Nothing panics: in a handler that would end the
    /// process with no word of the file. And what one part has is what all others say of it.
    #[test]
    fn whatever_a_file_says_its_pages_are_made_or_an_error() {
        in_a_process("child_makes_pages_of_damaged_files");
    }

    #[test]
    #[ignore = "whatever_a_file_says_its_pages_are_made_or_an_error starts it"]
    fn child_makes_pages_of_damaged_files() {
        use slean_pack::form::changed::Apart;
        let dir = std::env::temp_dir().join(format!("slean-late-damaged-{}", std::process::id()));
        let small = slean_pack::merge::package_of([pack_of(["Init", "Coe"])]).unwrap();
        let files = [small, values_of_all_kinds(300)].map(|file| Apart::of(&file).unwrap());
        let mut numbers = vec![0; 1 << 20];
        // (how many files have a region, and of how many parts of these there's an error)
        let (mut opened, mut errors, mut parts) = (0, 0, 0);
        for case in 0..200 {
            // (others with each size of a page)
            let random = &mut slean_base::random::Random::of_case(pages_of() as u64, case);
            let mut file = files[case as usize % 2].clone();
            for _ in 0..1 + random.below(3) {
                let pieces = file.pieces.len();
                let piece = &mut file.pieces[random.below(pieces)];
                if !piece.is_empty() {
                    let at = random.below(piece.len());
                    piece[at] = match random.chance(1, 2) {
                        true => piece[at] ^ 1 << random.below(8),
                        false => random.bits() as u8,
                    };
                }
            }
            if !random.chance(1, 8) {
                file.values_begin_again();
            }
            let Some(r) = region_of(&dir.join(case.to_string()), &file.file()) else {
                continue;
            };
            opened += 1;
            let (making, all) = (r.making(), r.rows.plan.size());
            let page = r.memory.page();
            let whole: Vec<_> = (0..all.div_ceil(page))
                .map(|k| {
                    let mut bytes = vec![0; page];
                    let made = making.make(k * page, &mut bytes, page, &mut numbers);
                    parts += 1;
                    errors += usize::from(made.is_err());
                    made.is_ok().then_some(bytes)
                })
                .collect();
            for _ in 0..200 {
                let word = random.below(all / 8);
                let words = (1 + random.below(40)).min(all / 8 - word);
                let (off, mut bytes) = (8 * word, vec![0; 8 * words]);
                let made = making.make(off, &mut bytes, page, &mut numbers);
                if made.is_err() {
                    continue;
                }
                for (k, its) in bytes.chunks(8).enumerate() {
                    let at = off + 8 * k;
                    if let Some(whole) = &whole[at / page] {
                        let there = &whole[at % page..at % page + 8];
                        assert_eq!(its, there, "case {case}, the word at {at}");
                    }
                }
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
        println!("{opened} of 200 files, {parts} pages of theirs, {errors} an error");
        assert!(opened > 100 && errors > 50 && parts - errors > 50);
    }

    /// spec 010 FR93: how many ranges of pages can be read is known at each moment, whoever opens which of them, and so many mappings they are. (Linux says how many these are.)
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
        let by_system = || match cfg!(target_os = "linux") {
            true => {
                let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
                let ours = maps.lines().filter(|l| l.contains("slean-terms"));
                ours.filter(|l| l.contains(" r--")).count()
            }
            false => by_words(),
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
        // (from the top on: Windows gives a stack its memory page by page)
        for word in words().rev() {
            // SAFETY: a word of this thread's stack, which has room for all of them, below what anybody uses.
            unsafe { word.write_volatile(PATTERN) };
        }
        f();
        // SAFETY: as above.
        let first = words().find(|word| unsafe { word.read_volatile() } != PATTERN);
        first.map_or(OWN, |word| top + OWN - word as usize)
    }

    /// The pages of all texts and numbers that the region's objects refer to, by their rows: what [`Making::make`] says is held against it.
    fn needs(r: &Region) -> std::collections::BTreeSet<usize> {
        use slean_term::{ExprView, NameNumber, NameView, NatValue};
        let (plan, page) = (&r.rows.plan, r.memory.page());
        let (terms, mut all) = (&plan.terms, std::collections::BTreeSet::new());
        let mut each = |from: usize, len: usize| all.extend(from / page..=(from + len - 1) / page);
        // (its header, and a NUL behind it)
        let text = |id: u32| {
            let at = plan.string(id).unwrap().start;
            (at, 32 + terms.str(id).unwrap().len() + 1)
        };
        // (as far behind the region's as its name or its expression, if it's no scalar)
        let mirror = r.rows.mirror - r.rows.base;
        let number = |n: u64, at: usize| (n >> 63 != 0).then_some((mirror + at, 32));
        for id in 0..terms.n_names {
            let its = match terms.name(id).unwrap() {
                NameView::Str(_, s) => Some(text(s.0)),
                NameView::Num(_, NameNumber::Small(n)) => {
                    number(n, plan.name(id).unwrap().unwrap())
                }
                _ => None,
            };
            its.into_iter().for_each(|(from, len)| each(from, len));
        }
        for id in 0..terms.n_exprs {
            let its = match terms.expr(id).unwrap() {
                ExprView::Str(s) => Some(text(s.0)),
                ExprView::Nat(NatValue::Small(n)) => number(n, plan.expr(id).unwrap()),
                _ => None,
            };
            its.into_iter().for_each(|(from, len)| each(from, len));
        }
        let values = plan.values.iter();
        for (values, id) in values.flat_map(|values| (0..values.len()).map(move |id| (values, id)))
        {
            for field in values.get(id).unwrap().fields() {
                if let Ref::Str(s) = field.unwrap() {
                    let (from, len) = text(s);
                    each(from, len);
                }
            }
        }
        all.into_iter().map(|page| r.pages.start + page).collect()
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
