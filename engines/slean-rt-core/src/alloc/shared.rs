//! spec 010 FR131: blocks of more than [`MEDIUM_MAX`](super::MEDIUM_MAX) bytes and up to [`MOST`], in segments that no thread has: every thread takes its blocks there and frees them, without a lock.
//!
//! A segment is its [`Head`] and [`UNITS`] units, and a block is a run of these. One word says which of them are free ([`Row::free`]): who takes a run clears its bits by one exchange, and who frees it sets them again. So a unit has one
//! owner at each moment: whoever has the block that it's of, or whoever has cleared its bit.
//!
//! **Where units lie:** not each at the beginning of a page. A processor's first cache has room for 8 or 12 lines that lie at the same place of a page, and its table of pages for 8 or 16 whose numbers end alike. Were all blocks to begin
//! alike, a table whose rows are blocks would have no column in the one from 16 rows on, and who goes down a column would take 2 to 7 times as long (md-block, Jan 2, 2027). So a unit is five lines longer than 64 KiB, and each segment's
//! first one begins further on than that of the segment before ([`begins`]). (That's why it has 56 and not 63: with room for 11 pages alone, 1,000 rows of 1 MB took 3 times as long as with this. The rest of it are addresses, which take
//! no memory. And an array of 8,192 words, which has 24 bytes before them, fits into a unit.)
//!
//! **Where a thread looks:** in the segment where it found its last block, and else from the first one on. So what's in use lies together, and the rest goes back to the system: `slean check` with 160 jobs held a tenth more where each
//! thread went on behind its last one. And those that come and go mostly have a word of their own: 160 threads that do nothing but take blocks and free them make 19 million a second (Jan 2, 2027; the C library with two arenas 0.8).
//! Where another thread has changed a word meanwhile the next one is tried, and a new segment is only made after a walk on which nobody was in the way.
//!
//! **What a unit holds:** zeros, as long as nobody has written there ([`Head::clean`]): who wants zeros clears the others alone. And its memory may have gone back to the system ([`Shared::give_back`]); on Windows nobody may touch it
//! then until it's asked for again, and macOS wants to be told ([`Head::gone`]). Both words are written by the unit's owner alone. What went back isn't taken for zeros: macOS may leave it as it was, Linux does where somebody has locked
//! it (`mlock`), and so do some emulators that say they've taken it. And two units side by side have a page in common, where the one ends and the other begins: it goes back with both alone.

use super::{SEG_HEADER, SEG_SIZE, SWEEP_EVERY_MS, Segment, age, now_ms, purge_delay_ms};
use core::cell::Cell;
use core::mem::offset_of;
use core::ptr::{null, null_mut, with_exposed_provenance_mut};
use core::sync::atomic::{
    AtomicBool, AtomicPtr, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering::*,
};

/// The longest block here, a huge page: a longer one has pages of its own from the C library (FR38).
pub(super) const MOST: usize = slean_os::large_blocks::HUGE_PAGE;
/// A line of the processor's cache: no block is aligned to more.
pub(super) const LINE: usize = 64;
/// How long a unit is. (Who copies a block to the next one takes a third longer where that begins up to three lines further on its page: so it's five.)
const UNIT: usize = (64 << 10) + 5 * LINE;
/// How many a segment has.
const UNITS: usize = 56;
const _: () = assert!(UNITS <= u64::BITS as usize && units(MOST) <= UNITS as u32);
/// The bits of all.
const ALL: u64 = ones(UNITS as u32);

/// Where the first unit of the segment at `head` begins: four small pages less a line further on than in the segment before, as far as there's room, and then from the front again. (Of all such steps this is one of the best for tables
/// of up to 2,000 rows, each of 1 to 32 units, by how many of them have to share a place in the first cache or in the table of pages, with pages of 4 or of 16 KiB.)
const fn begins(head: usize) -> usize {
    const PAGE: usize = 4 << 10;
    const PLACES: usize = (BESIDES - size_of::<Head>()) / PAGE * PAGE / LINE;
    head + size_of::<Head>() + head / SEG_SIZE * (4 * PAGE / LINE - 1) % PLACES * LINE
}

/// What a segment begins with.
#[repr(C, align(128))]
struct Head {
    /// Where a heap's segment has its thread's number and its heap: nobody's, and none. So whoever frees a block there without knowing whose it is comes here ([`free_remote`](super::free_remote)).
    nobodys: [usize; 2],
    /// Where the word is that says which of its units are free ([`Row::free`]).
    free: *const AtomicU64,
    /// The units that hold zeros, whoever has them.
    clean: AtomicU64,
    /// Those whose memory the system has back.
    gone: AtomicU64,
    /// How many units the block has that begins at each, 0 for none. (Who frees one says a size too, but that of an array goes by its capacity, which C code may have changed.)
    long: [AtomicU8; UNITS],
    /// Since when each is free ([`now_ms`]).
    since: [AtomicU32; UNITS],
}

/// What a segment has besides its units.
const BESIDES: usize = SEG_SIZE - UNITS * UNIT;
const _: () = assert!(size_of::<Head>() <= SEG_HEADER && SEG_HEADER <= BESIDES);
const _: () =
    assert!(offset_of!(Segment, owner) == 0 && offset_of!(Segment, heap) == size_of::<usize>());

impl Head {
    fn free(&self) -> &AtomicU64 {
        // SAFETY: a word of a row, which stays for good.
        unsafe { &*self.free }
    }
}

/// How many segments a row has room for: 16 GiB's.
const IN_A_ROW: usize = 4095;

/// The words of many segments side by side. To go through those of 1,000 segments, 4 GiB, takes a microsecond; it took 33 while each segment had its own.
#[repr(C, align(128))]
struct Row {
    /// How many segments have a place here. (One whose word is 0 may not be there yet.)
    many: AtomicUsize,
    /// The row after this one, if there are more.
    next: AtomicPtr<Row>,
    /// Which units of each are free. What was written there before is seen by whoever takes them.
    free: [AtomicU64; IN_A_ROW],
    /// Where each is.
    at: [AtomicPtr<Head>; IN_A_ROW],
}

const _: () = assert!(size_of::<Row>() == 64 << 10);

impl Row {
    const fn new() -> Row {
        Row {
            many: AtomicUsize::new(0),
            next: AtomicPtr::new(null_mut()),
            free: [const { AtomicU64::new(0) }; IN_A_ROW],
            at: [const { AtomicPtr::new(null_mut()) }; IN_A_ROW],
        }
    }

    /// This one and those after it.
    fn on(&self) -> impl Iterator<Item = &Row> {
        // SAFETY: a row stays for good, and it was there before its address was.
        core::iter::successors(Some(self), |row| unsafe { row.next.load(SeqCst).as_ref() })
    }

    /// `many` units side by side of the segment at place `i`, which were free, and are the caller's now. `met` says if they were free and another thread was quicker.
    fn take(&self, i: usize, many: u32, met: &mut bool) -> Option<Run> {
        let free = self.free[i].load(Relaxed);
        let first = place(free, many)?;
        let left = free & !(ones(many) << first);
        match self.free[i].compare_exchange(free, left, Acquire, Relaxed) {
            Ok(_) => {
                LAST.set((self, i));
                // (it was there before anything of it was free)
                let head = self.at[i].load(Relaxed);
                Some(Run { head, first, many })
            }
            Err(_) => {
                *met = true;
                None
            }
        }
    }

    /// The one after it, which is made if there's none.
    fn after(&self) -> &Row {
        let there = self.next.load(SeqCst);
        // SAFETY: as above.
        if let Some(there) = unsafe { there.as_ref() } {
            return there;
        }
        let new = super::os_pages(size_of::<Row>());
        let its = with_exposed_provenance_mut(new);
        match (self.next).compare_exchange(null_mut(), its, SeqCst, SeqCst) {
            // SAFETY: pages of zeros, which are an empty row.
            Ok(_) => unsafe { &*its },
            // SAFETY: the pages that nobody else has heard of; and a row, as above.
            Err(other) => unsafe {
                super::os_free(new, size_of::<Row>());
                &*other
            },
        }
    }
}

/// The segments of this kind that a process has.
#[repr(align(128))]
pub(super) struct Shared {
    first: Row,
    /// When a thread looked last for memory to give back ([`Shared::give_back`]).
    looked: AtomicU32,
    /// Whether units may be free that have their memory. Who frees some says so after that, and who looks for them takes it back before: so there are none that nobody hears of. (That goes by the one order that all threads see: `SeqCst`,
    /// here and for what both read and write besides, which segments there are and what's free of them.)
    some_have_theirs: AtomicBool,
}

/// `many` units of the segment at `head`, side by side from `first` on.
#[derive(Clone, Copy)]
struct Run {
    head: *mut Head,
    first: u32,
    many: u32,
}

impl Run {
    fn mask(self) -> u64 {
        ones(self.many) << self.first
    }

    fn at(self) -> *mut u8 {
        let at = |head| begins(head) + self.first as usize * UNIT;
        self.head.map_addr(at).cast()
    }

    fn len(self) -> usize {
        self.many as usize * UNIT
    }

    /// The system's pages that hold nothing but these units, if `whole`, or all that have a part of them: from where, and up to where.
    fn pages(self, whole: bool) -> (usize, usize) {
        let (from, page) = (self.at().addr(), slean_os::page_size());
        let to = from + self.len();
        match whole {
            true => super::whole_pages(from, to, page),
            false => (from / page * page, to.next_multiple_of(page)),
        }
    }
}

/// The `many` lowest bits, at least one.
const fn ones(many: u32) -> u64 {
    u64::MAX >> (u64::BITS - many)
}

/// How many units a block of `size` bytes has.
const fn units(size: usize) -> u32 {
    size.div_ceil(UNIT) as u32
}

/// The lowest place from which on `free` has `many` bits set side by side.
const fn place(free: u64, many: u32) -> Option<u32> {
    // (where `have` of them begin)
    let (mut begins, mut have) = (free, 1);
    while have < many && begins != 0 {
        let more = if have < many - have {
            have
        } else {
            many - have
        };
        begins &= begins >> more;
        have += more;
    }
    match begins {
        0 => None,
        _ => Some(begins.trailing_zeros()),
    }
}

/// The places of the bits that `all` has.
fn bits(mut all: u64) -> impl Iterator<Item = u32> {
    core::iter::from_fn(move || {
        let next = (all != 0).then(|| all.trailing_zeros());
        all &= all.wrapping_sub(1);
        next
    })
}

thread_local! {
    /// The segment in which this thread found its last block, by its row and its place there.
    static LAST: Cell<(*const Row, usize)> = const { Cell::new((null(), 0)) };
}

impl Shared {
    pub(super) const fn new() -> Shared {
        Shared {
            first: Row::new(),
            looked: AtomicU32::new(0),
            some_have_theirs: AtomicBool::new(false),
        }
    }

    /// The places that segments have, each once.
    fn places(&self) -> impl Iterator<Item = (&Row, usize)> {
        let of = |row: &Row| 0..row.many.load(SeqCst);
        let rows = self.first.on();
        rows.flat_map(move |row| of(row).map(move |i| (row, i)))
    }

    /// The segments.
    fn each(&self) -> impl Iterator<Item = &Head> {
        let all = self.places().map(|(row, i)| row.at[i].load(SeqCst));
        // SAFETY: a segment stays for good, and its head was there before its address was.
        all.filter_map(|head| unsafe { head.as_ref() })
    }

    /// A block of `size` bytes at the beginning of a line, which is the caller's; zeros, if it's to be `zeros`. `segment` makes a new segment: zeros, aligned to its size.
    pub(super) fn take(&self, size: usize, zeros: bool, segment: impl Fn() -> usize) -> *mut u8 {
        let many = units(size);
        let run = loop {
            let ((last, i), mut met) = (LAST.get(), false);
            // SAFETY: a row stays for good.
            let last = unsafe { last.as_ref() }.map(|row| (row, i));
            let mut all = last.into_iter().chain(self.places());
            if let Some(run) = all.find_map(|(row, i)| row.take(i, many, &mut met)) {
                break run;
            }
            // (where others were quicker there may be room still)
            if !met {
                break self.more(many, segment());
            }
        };
        // SAFETY: the run is this thread's from now on.
        unsafe {
            (*run.head).long[run.first as usize].store(many as u8, Relaxed);
            is_used(run, if zeros { size } else { 0 });
        }
        run.at()
    }

    /// The new segment at `at`, and the first `many` units of it, which are the caller's.
    fn more(&self, many: u32, at: usize) -> Run {
        let run = Run {
            head: with_exposed_provenance_mut(at),
            first: 0,
            many,
        };
        let has_room = |many: usize| (many < IN_A_ROW).then_some(many + 1);
        let mut row = &self.first;
        let i = loop {
            match row.many.try_update(SeqCst, SeqCst, has_room) {
                Ok(i) => break i,
                Err(_) => row = row.after(),
            }
        };
        // SAFETY: a new segment, zeros, which nobody else has until its address is there.
        unsafe {
            (*run.head).nobodys = [0; 2];
            (*run.head).free = &raw const row.free[i];
            (*run.head).clean.store(ALL, Relaxed);
        }
        row.at[i].store(run.head, SeqCst);
        row.free[i].store(ALL & !run.mask(), SeqCst);
        LAST.set((row, i));
        run
    }

    /// The block at `p` is free.
    ///
    /// # Safety
    /// The caller had it.
    pub(super) unsafe fn free(&self, p: *mut u8) {
        // SAFETY: the caller's contract.
        unsafe {
            let (run, now) = (run_of(p), now_ms());
            (*run.head).long[run.first as usize].store(0, Relaxed);
            self.is_free(run, now);
            // (who sweeps a heap has nothing half done, and looks in time. A program may have nobody who does: one thread that computes for hours, say)
            self.give_back(now, 2 * SWEEP_EVERY_MS, purge_delay_ms);
        }
    }

    /// # Safety
    /// The run was the caller's.
    unsafe fn is_free(&self, run: Run, now: u32) {
        // SAFETY: a segment stays for good.
        let head = unsafe { &*run.head };
        let its = run.first as usize..(run.first + run.many) as usize;
        let its = head.since[its].iter();
        its.for_each(|since| since.store(now, Relaxed));
        head.free().fetch_or(run.mask(), SeqCst);
        // (read alone, mostly: every thread that frees a block comes here)
        if !self.some_have_theirs.load(SeqCst) {
            self.some_have_theirs.store(true, SeqCst);
        }
    }

    /// Whether the block at `p` has `size` bytes from here on, where it lies. It gets shorter in any case, and longer where what's behind it is free.
    ///
    /// # Safety
    /// The caller has the block, and there are blocks of `size` bytes here.
    pub(super) unsafe fn has(&self, p: *mut u8, size: usize) -> bool {
        // SAFETY: the caller's contract.
        unsafe {
            let run = run_of(p);
            let (head, many) = (&*run.head, units(size));
            let rest = Run {
                first: run.first + many.min(run.many),
                many: many.abs_diff(run.many),
                ..run
            };
            if many > run.many {
                if run.first + many > UNITS as u32 {
                    return false;
                }
                let free = head.free().load(Relaxed);
                let left = free & !rest.mask();
                // (where another thread has changed the word meanwhile, it doesn't, and the caller copies it)
                if free & rest.mask() != rest.mask()
                    || (head.free().compare_exchange(free, left, Acquire, Relaxed)).is_err()
                {
                    return false;
                }
                is_used(rest, 0);
            }
            head.long[run.first as usize].store(many as u8, Relaxed);
            if many < run.many {
                self.is_free(rest, now_ms());
            }
            true
        }
    }

    /// The memory of units that are free for `delay` ms or longer goes back to the system. Whether some may be free that have theirs still.
    ///
    /// These units are everybody's, so one thread looks for all, at most once in `every` ms: whoever sweeps its own heap or ends, or frees a block when nobody has looked for long. (`delay` is asked for once that's so: the first time it's read from the environment.)
    pub(super) fn give_back(&self, now: u32, every: u32, delay: impl FnOnce() -> u32) -> bool {
        if !self.some_have_theirs.load(Relaxed) {
            return false;
        }
        let looked = self.looked.load(Relaxed);
        let looks = || (self.looked.compare_exchange(looked, now, Relaxed, Relaxed)).is_ok();
        if age(looked, now) < every || !looks() {
            return true;
        }
        let delay = delay();
        self.some_have_theirs.store(false, SeqCst);
        let mut stay = false;
        for head in self.each() {
            // Of the units `of`, those that have memory (what has never been written has none), and those of them that are old.
            let mut asks = |of: u64| {
                let has = of & !(head.gone.load(Relaxed) | head.clean.load(Relaxed));
                let is_old =
                    |unit: &u32| age(head.since[*unit as usize].load(Relaxed), now) >= delay;
                let old = bits(has)
                    .filter(is_old)
                    .fold(0, |old, unit| old | 1 << unit);
                stay |= old != has;
                (has, old)
            };
            let free = head.free().load(SeqCst);
            // (after that: what's said here of a unit is as its last owner left it)
            let (has, old) = asks(free);
            if old == 0 {
                continue;
            }
            // (with those beside them that have none any more, for the page in common)
            let all = old | (old << 1 | old >> 1) & free & !has;
            // (from here on they're this thread's, but for those that others have taken meanwhile. And what was taken and freed again since it was asked isn't old any more)
            let mine = head.free().fetch_and(!all, Acquire) & all;
            let (has, old) = asks(mine);
            let goes = old | mine & !has;
            let mut left = goes;
            while left != 0 {
                let first = left.trailing_zeros();
                let run = Run {
                    head: core::ptr::from_ref(head).cast_mut(),
                    first,
                    many: (!(left >> first)).trailing_zeros(),
                };
                left &= !run.mask();
                let (from, to) = run.pages(true);
                if from < to {
                    // SAFETY: pages that hold nothing but units that are this thread's, and no block's.
                    unsafe { slean_os::give_back(from, to - from) };
                }
            }
            head.gone.fetch_or(goes, Relaxed);
            head.free().fetch_or(mine, Release);
        }
        if stay {
            self.some_have_theirs.store(true, SeqCst);
        }
        stay
    }

    /// What these segments hold, each of their bytes counted once.
    pub(super) fn holds(&self) -> super::HeapUse {
        let mut all = super::HeapUse::default();
        for head in self.each() {
            let free = head.free().load(Acquire);
            let none = free & (head.gone.load(Relaxed) | head.clean.load(Relaxed));
            let bytes = |units: u64| units.count_ones() as usize * UNIT;
            all.live += bytes(ALL & !free);
            all.free_pages += bytes(free & !none);
            // (and what lies before the first one and behind the last)
            all.purged += bytes(none) + BESIDES - SEG_HEADER;
            all.segments += 1;
        }
        all
    }
}

/// The owner of `run` is about to write there, and its first `zeros` bytes are to be zeros.
///
/// # Safety
/// The run is the caller's.
unsafe fn is_used(run: Run, zeros: usize) {
    // SAFETY: the caller's contract; a segment stays for good.
    unsafe {
        let (head, mask) = (&*run.head, run.mask());
        if head.gone.load(Relaxed) & mask != 0 {
            head.gone.fetch_and(!mask, Relaxed);
            // (what never went back stays as it is, and so does what the one beside it has of a page)
            let (from, to) = run.pages(false);
            super::take_back(from, to);
        }
        let clean = head.clean.load(Relaxed) & mask;
        if clean != 0 {
            head.clean.fetch_and(!mask, Relaxed);
        }
        for unit in (0..units(zeros)).filter(|unit| clean >> (run.first + unit) & 1 == 0) {
            let from = unit as usize * UNIT;
            run.at().add(from).write_bytes(0, (zeros - from).min(UNIT));
        }
    }
}

/// The units of the block at `p`.
///
/// # Safety
/// The caller has it.
unsafe fn run_of(p: *mut u8) -> Run {
    let head: *mut Head = p.map_addr(|p| p & !(SEG_SIZE - 1)).cast();
    let first = (p.addr() - begins(head.addr())) / UNIT;
    // SAFETY: a block lies in a segment of this kind, which begins with its head.
    let many = unsafe { (*head).long[first].load(Relaxed) }.into();
    if many == 0 {
        super::internal_panic(b"a block is free that somebody frees");
    }
    Run {
        head,
        first: first as u32,
        many,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::sync::Mutex;

    /// Segments of a test's own. (From the system: the tests are threads of one process, and its blocks go to the process's.)
    fn segment() -> usize {
        // SAFETY: a fresh segment.
        unsafe { super::super::os_alloc_segment(false) as usize }
    }

    /// spec 010 FR131: the place of a run is the lowest one that has so many units side by side, as a look at each place finds it: for every length and words of all kinds.
    #[test]
    fn a_run_is_found_where_there_is_one() {
        let by_looking = |free: u64, many: u32| {
            let fits = |at: &u32| (*at..at + many).all(|unit| free >> unit & 1 != 0);
            (0..=u64::BITS - many).find(fits)
        };
        let mut random = slean_base::random::Random::new(131);
        let some = (0..20_000).map(|i| match i % 4 {
            0 => random.bits(),
            1 => random.bits() | random.bits(),
            2 => random.bits() | random.bits() | random.bits(),
            _ => !(random.bits() & random.bits() & random.bits() & random.bits()),
        });
        for free in [0, 1, !0, !1, 1 << 63, ones(33), !ones(31)]
            .into_iter()
            .chain(some)
        {
            for many in 1..=u64::BITS {
                assert_eq!(
                    place(free, many),
                    by_looking(free, many),
                    "{free:#x} {many}"
                );
            }
            assert_eq!(bits(free).fold(0, |all, unit| all | 1 << unit), free);
        }
    }

    /// spec 010 FR131: blocks of all sizes, by turns taken, made longer and shorter where they lie, and freed: none lies on another one, each holds what was written, one that's to be zeros is, whatever lay there before, and as soon
    /// as all are free all units are.
    #[test]
    fn no_block_lies_on_another() {
        let (all, mut random) = (Shared::new(), slean_base::random::Random::new(7));
        let mut live: Vec<(*mut u8, usize, u8)> = Vec::new();
        let sizes = |random: &mut slean_base::random::Random| match random.below(4_u8) {
            0 => UNIT,
            1 => 1 + random.below(MOST),
            2 => 32 * 1024 + 1 + random.below(100_usize << 10),
            _ => MOST - random.below(70_000_usize),
        };
        // (the first and the last byte of each unit, and the block's last one)
        let places = |size: usize| {
            (0..size.div_ceil(UNIT))
                .flat_map(move |unit| [unit * UNIT, (unit + 1) * UNIT - 1])
                .filter(move |at| *at < size)
                .chain([size - 1])
        };
        let (mut longer, mut stayed) = (0, 0);
        for round in 0..30_000_u32 {
            let tag = (round % 251 + 1) as u8;
            let size = sizes(&mut random);
            match (live.len(), random.below(8_u8)) {
                (0..4, _) | (4..200, 0..4) => {
                    let zeros = round % 3 == 0;
                    let p = all.take(size, zeros, segment);
                    // SAFETY: a block that the test has.
                    let (at, run) = (p.addr() % SEG_SIZE, unsafe { run_of(p) });
                    assert!(
                        at % LINE == 0 && at >= size_of::<Head>() && at + run.len() <= SEG_SIZE
                    );
                    assert!(run.at() == p && run.many == units(size));
                    // SAFETY: a block of this size, which the test has.
                    unsafe {
                        assert!(!zeros || places(size).all(|at| p.add(at).read() == 0));
                        places(size).for_each(|at| p.add(at).write(tag));
                    }
                    live.push((p, size, tag));
                }
                (n, 4..6) => {
                    let (p, was, tag) = live[random.below(n)];
                    // SAFETY: a block that the test has.
                    let has = unsafe { all.has(p, size) };
                    assert!(has || units(size) > units(was), "one always gets shorter");
                    longer += u32::from(has && units(size) > units(was));
                    stayed += u32::from(!has);
                    // SAFETY: as far as it was written and it still goes.
                    let holds = |at| unsafe { p.add(at).read() == tag };
                    assert!(places(was).filter(|at| *at < size.min(was)).all(holds));
                    if has {
                        // SAFETY: a block of this size from here on.
                        places(size).for_each(|at| unsafe { p.add(at).write(tag) });
                        live.iter_mut().find(|(q, ..)| *q == p).unwrap().1 = size;
                    }
                }
                (n, _) => {
                    let (p, size, tag) = live.swap_remove(random.below(n));
                    // SAFETY: a block that the test had.
                    unsafe {
                        assert!(places(size).all(|at| p.add(at).read() == tag));
                        all.free(p);
                    }
                }
            }
        }
        assert!(longer > 500 && stayed > 500, "{longer} {stayed}");
        let held: usize = live
            .iter()
            .map(|(_, size, _)| units(*size) as usize * UNIT)
            .sum();
        let holds = all.holds();
        assert_eq!(holds.live, held);
        let sum = holds.live + holds.free_pages + holds.purged + holds.segments * SEG_HEADER;
        assert_eq!(sum, holds.segments * SEG_SIZE, "each byte is counted once");
        // SAFETY: blocks that the test had.
        live.into_iter().for_each(|(p, ..)| unsafe { all.free(p) });
        assert!(all.each().all(|head| head.free().load(Relaxed) == ALL));
        assert!(
            all.each()
                .all(|head| head.long.iter().all(|long| long.load(Relaxed) == 0))
        );
    }

    /// spec 010 FR131: where blocks begin that are taken one after the other, of each number of units and from any segment on. Of 200 of them at most 8 begin at the same line of a page, and as many as that a processor's first cache holds;
    /// and of 1,000 at most 16 on pages that share one of 256 places in its table of pages, as many as that holds. (Red first, with units of 64 KiB: all 200 at the same line, and of 16 units all 1,000 at the same place.)
    #[test]
    fn blocks_begin_at_all_places_of_a_page() {
        let most = |many: u32, rows: usize, from: usize, unit: usize, places: usize| {
            let in_each = UNITS / many as usize;
            let mut at = vec![0_u32; places];
            for row in 0..rows {
                let head = with_exposed_provenance_mut((from + row / in_each) * SEG_SIZE);
                let first = row as u32 % in_each as u32 * many;
                at[Run { head, first, many }.at().addr() / unit % places] += 1;
            }
            *at.iter().max().unwrap()
        };
        let mut random = slean_base::random::Random::new(4);
        for many in 1..=units(MOST) {
            for _ in 0..50 {
                let from = random.below(1_usize << 25);
                let lines = most(many, 200, from, LINE, 4096 / LINE);
                let pages = most(many, 1000, from, 4096, 256);
                assert!(
                    lines <= 8 && pages <= 16,
                    "{many} units: {lines} and {pages}"
                );
            }
        }
    }

    /// spec 010 FR131: what goes back is never taken for zeros, as the system may leave it as it was: here somebody has locked it. (Red first: all of the block had old bytes.)
    #[cfg(unix)]
    #[test]
    fn zeros_are_zeros_where_the_memory_did_not_go_back() {
        let all = Shared::new();
        // SAFETY: blocks of these sizes, which the test has until it frees them.
        unsafe {
            let p = all.take(2 * UNIT, false, segment);
            p.write_bytes(7, 2 * UNIT);
            assert_eq!(
                libc::mlock(p.cast(), UNIT),
                0,
                "{}",
                super::super::last_error()
            );
            all.free(p);
            all.give_back(now_ms(), 0, || 0);
            assert_eq!(all.holds().free_pages, 0);
            let zeros = all.take(2 * UNIT, true, segment);
            assert!(zeros == p && (0..2 * UNIT).all(|at| zeros.add(at).read() == 0));
            libc::munlock(p.cast(), UNIT);
            all.free(zeros);
        }
    }

    /// spec 010 FR131: what's free for long goes back, all of it and nothing else, and comes again: as zeros for who wants these, and as memory for the others. What's free for less stays, and so does a block.
    #[test]
    fn what_is_free_for_long_goes_back() {
        let all = Shared::new();
        // SAFETY: blocks of these sizes, which the test has until it frees them.
        unsafe {
            let [a, b, c] = [3 * UNIT, 5 * UNIT, 2 * UNIT].map(|size| {
                let p = all.take(size, false, segment);
                p.write_bytes(1, size);
                p
            });
            all.free(a);
            all.free(c);
            let before = all.holds();
            assert_eq!([before.live, before.free_pages], [5 * UNIT, 5 * UNIT]);
            // (a minute is more than this test takes)
            assert!(all.give_back(now_ms(), 0, || 60_000) && all.holds() == before);
            std::thread::sleep(std::time::Duration::from_millis(5));
            assert!(!all.give_back(now_ms(), 0, || 1), "none is left");
            let after = all.holds();
            assert_eq!([after.live, after.free_pages], [5 * UNIT, 0]);
            assert_eq!(after.purged, before.purged + 5 * UNIT);
            assert!(
                (0..5 * UNIT).all(|at| b.add(at).read() == 1),
                "a block stays"
            );
            // (the same units again, by way of both)
            let zeros = all.take(3 * UNIT, true, segment);
            assert!(zeros == a && (0..3 * UNIT).all(|at| zeros.add(at).read() == 0));
            let other = all.take(2 * UNIT, false, segment);
            other.write_bytes(3, 2 * UNIT);
            assert!(other == c && other.add(2 * UNIT - 1).read() == 3);
            assert_eq!(all.holds().purged, before.purged);
            // (who comes before the time is over hears that there is some; and that there's none, as long as nobody has freed any since one has looked)
            assert!(!all.give_back(now_ms(), 60_000, || 0), "nothing is free");
            all.free(other);
            assert!(all.give_back(now_ms(), 60_000, || 0) && all.holds().free_pages == 2 * UNIT);
            assert!(!all.give_back(now_ms(), 0, || 0) && !all.give_back(now_ms(), 60_000, || 0));
            assert_eq!(all.holds().free_pages, 0);
            [b, zeros].into_iter().for_each(|p| all.free(p));
        }
    }

    /// spec 010 FR131: threads that take, free each other's, make longer and give back at the same time have no unit twice, and none gets lost.
    #[test]
    fn threads_have_units_of_their_own() {
        let all = &Shared::new();
        let given: &Mutex<Vec<(usize, usize, u8)>> = &Mutex::default();
        let rounds: usize = match cfg!(any(debug_assertions, feature = "asan")) {
            true => 2_000,
            false => 20_000,
        };
        slean_base::sync::scope(|s| {
            for thread in 0..8_u8 {
                s.spawn(move || {
                    let mut random = slean_base::random::Random::new(thread.into());
                    let tag = thread + 1;
                    let writes = |p: *mut u8, size: usize, tag: u8| {
                        // SAFETY: a block of this size, which the thread has.
                        (0..size)
                            .step_by(UNIT / 2)
                            .for_each(|at| unsafe { p.add(at).write_volatile(tag) });
                    };
                    let ends = |(p, size, tag): (usize, usize, u8)| {
                        let p: *mut u8 = core::ptr::with_exposed_provenance_mut(p);
                        // SAFETY: a block of this size, which the thread has now.
                        unsafe {
                            for at in (0..size).step_by(UNIT / 2) {
                                assert_eq!(
                                    p.add(at).read_volatile(),
                                    tag,
                                    "nobody else wrote there"
                                );
                            }
                            all.free(p);
                        }
                    };
                    for round in 0..rounds {
                        let size = 1 + random.below(MOST / 4);
                        let zeros = round % 4 == 0;
                        let p = all.take(size, zeros, segment);
                        // SAFETY: a block of this size, which the thread has.
                        let is_zero = |at| unsafe { p.add(at).read_volatile() == 0 };
                        assert!(!zeros || (0..size).step_by(UNIT / 2).all(is_zero));
                        writes(p, size, tag);
                        let more = size + random.below(MOST / 4);
                        // SAFETY: the thread's block.
                        let size = match round % 3 == 0 && unsafe { all.has(p, more) } {
                            true => more,
                            false => size,
                        };
                        writes(p, size, tag);
                        let its = (p.expose_provenance(), size, tag);
                        // (every other one is freed by whoever comes for it)
                        let other = match round % 2 == 0 {
                            true => Some(its),
                            false => {
                                let mut given = given.lock().unwrap();
                                given.push(its);
                                let at = random.below(given.len());
                                (given.len() > 32).then(|| given.swap_remove(at))
                            }
                        };
                        other.into_iter().for_each(ends);
                        if round % 64 == 0 {
                            all.give_back(now_ms(), 0, || 0);
                        }
                    }
                });
            }
        });
        let left = given.lock().unwrap();
        let held: usize = left
            .iter()
            .map(|(_, size, _)| units(*size) as usize * UNIT)
            .sum();
        assert_eq!(all.holds().live, held);
    }

    /// spec 010 FR131: a block that somebody frees twice ends the process, and takes nobody's units away.
    #[test]
    fn a_block_is_freed_once() {
        let test = "alloc::shared::tests::a_block_is_freed_once";
        const ALONE: &str = "THIS_TEST_ALONE";
        if std::env::var_os(ALONE).is_some() {
            let all = Shared::new();
            let p = all.take(UNIT, false, segment);
            // SAFETY: none: that's what is asked.
            unsafe { [p, p].into_iter().for_each(|p| all.free(p)) };
            return;
        }
        let its = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env(ALONE, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&its.stderr);
        assert!(
            !its.status.success() && said.contains("a block is free that somebody frees"),
            "{its:?}"
        );
    }
}
