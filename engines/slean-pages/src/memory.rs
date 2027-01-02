//! The memory of all regions: addresses that nobody can read, whose bytes are written elsewhere before anybody can ([`late::Bytes`]);
//! the tables of what's known of the regions' rows and pages; and the rooms where pages are made. The process has one of each, so that a region costs a part of them
//! and nothing of its own: there may be thousands. Everything here but what makes them may be called in a signal handler.

// Memory that's the process's for good.
#![allow(unsafe_code)]

use crate::region::Region;
use crate::words::Words;
use slean_base::sync::{Mutex, OnceLock};
use slean_os::{late, pages};
use std::sync::atomic::{AtomicPtr, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering::*};

/// How many bytes are opened at once at most: 256 pages of 4 KiB.
pub(crate) const AT_ONCE: usize = 1 << 20;

/// The process's memory for what's made late. Nothing of it is ever given back: whoever has an address may read there as long as the process lives.
///
/// The regions lie in its first half, one right behind the other: where two that follow each other can be read, that's one mapping to the system, and a process has only
/// so many. The second half is the mirror ([`crate::make`]), hardly any of which is ever read; from its end downwards it has a page for each region that nobody can ever
/// read.
pub(crate) struct Memory {
    base: usize,
    len: usize,
    bytes: late::Bytes,
    /// The process that made it has this mark, and none that came out of it by a `fork` ([`Memory::is_own`]).
    mark: slean_os::fork::Mark,
    /// How many bytes can be read at once at least: as many as a page of the system's has, and more on Windows ([`late::least`]). "Page" means that here.
    page: usize,
    /// What's known of each of its pages.
    pub(crate) words: Words,
    /// Where the slots of the regions lie, and how many there are.
    slots: usize,
    n: AtomicUsize,
    taken: Mutex<Taken>,
    /// The rooms where pages are made, by how many numbers there's room for beside them ([`Memory::rooms`]).
    rooms: [OnceLock<Option<Rooms>>; 48],
    /// How many ranges of pages may be open before more than one is opened at once ([`crate::region::ranges`]). (Asked here, once: a signal handler can't read the environment, and a process has
    /// thousands of regions.)
    pub(crate) ranges: usize,
}

static MEMORY: OnceLock<Option<Memory>> = OnceLock::new();

/// How much of it is given out.
struct Taken {
    addresses: usize,
    parts: late::Parts,
    tables: Grows,
    slots: Grows,
}

/// Where a region begins in the memory, and the region, once somebody may have an address in it.
pub(crate) struct Slot {
    off: AtomicUsize,
    pub(crate) region: AtomicPtr<Region>,
}

/// Memory that grows, zeros at first. Its addresses are taken at the start, so that nothing in it ever moves; what can be written of it is doubled whenever that's too
/// little, for where a system counts that.
struct Grows {
    at: usize,
    len: usize,
    taken: usize,
    writable: usize,
}

/// How much can be written at first.
const FIRST: usize = 1 << 20;

impl Grows {
    fn new(len: usize) -> Option<Grows> {
        let at = pages::reserve(len)?;
        pages::is_sparse(at, len);
        Some(Grows {
            at,
            len,
            taken: 0,
            writable: 0,
        })
    }

    /// `n` bytes more, at a multiple of 8. `None` where there's no room.
    fn take(&mut self, n: usize) -> Option<usize> {
        let end = self.taken.checked_add(n)?.checked_next_multiple_of(8)?;
        if end > self.len {
            return None;
        }
        if end > self.writable {
            let writable = end.max(2 * self.writable).max(FIRST);
            let writable = writable
                .checked_next_multiple_of(slean_os::page_size())?
                .min(self.len);
            // SAFETY: whole pages of its own, which nobody has yet.
            if !unsafe { pages::let_write(self.at + self.writable, writable - self.writable) } {
                return None;
            }
            self.writable = writable;
        }
        let at = self.at + self.taken;
        self.taken = end;
        Some(at)
    }
}

impl Memory {
    /// The process's one, made now if it isn't there. `None` where the system gives no room, or a limit of the user's is in the way.
    pub(crate) fn of_the_process() -> Option<&'static Memory> {
        MEMORY.get_or_init(|| Memory::new(late::least())).as_ref()
    }

    /// Whether the calling process made it. One that came out of another by a `fork`, and goes on, has the same bytes, and gives out addresses by itself: so it has no region of its
    /// own, or what it writes would be in the other's. (In a region that both have, both write the same.)
    pub(crate) fn is_own(&self) -> bool {
        self.mark.is_there()
    }

    /// The process's one, if it's there.
    pub(crate) fn there() -> Option<&'static Memory> {
        MEMORY.get()?.as_ref()
    }

    /// One whose pages have `page` bytes, as the system's have.
    fn new(page: usize) -> Option<Memory> {
        let room = late::room()?;
        let (bytes, parts) = late::Bytes::of(room);
        // (a row's word has 8 bytes and 2 bits there, and its object 32 bytes of addresses at least)
        let tables = Grows::new(room.len / 2)?;
        // (and no region is shorter than a page)
        let slots = Grows::new(room.len / 2 / page * size_of::<Slot>())?;
        let words = pages::new(room.len / page)?;
        // (few of them are ever written, far from each other)
        pages::is_sparse(words, room.len / page);
        // SAFETY: new memory, zeros, a byte for each page; from here on only atomic operations change it.
        let words =
            unsafe { core::slice::from_raw_parts(words as *const AtomicU8, room.len / page) };
        Some(Memory {
            base: room.at,
            len: room.len,
            bytes,
            mark: slean_os::fork::Mark::new()?,
            page,
            words: Words::new(words),
            slots: slots.at,
            n: AtomicUsize::new(0),
            taken: Mutex::new(Taken {
                addresses: 0,
                parts,
                tables,
                slots,
            }),
            rooms: [const { OnceLock::new() }; 48],
            ranges: crate::region::ranges(),
        })
    }

    /// Its rooms with room for `beside` numbers, or for up to twice as many. `None` where the system refuses.
    pub(crate) fn rooms(&self, beside: usize) -> Option<&Rooms> {
        let beside = beside.max(AT_ONCE).checked_next_power_of_two()?;
        let its = self.rooms.get(beside.trailing_zeros() as usize)?;
        its.get_or_init(|| Rooms::new(beside)).as_ref()
    }

    /// Room for a region of `len` bytes, whole pages, that nobody can read yet: where it begins in the memory, the slot for it, and `tables` bytes for what's known of its
    /// rows. `None` where there's no room.
    pub(crate) fn take(&self, len: usize, tables: usize) -> Option<(usize, &Slot, Tables)> {
        assert!(len > 0 && len % self.page == 0);
        let mut taken = self.taken.lock().unwrap_or_else(|e| e.into_inner());
        let (off, n) = (taken.addresses, self.n.load(Relaxed));
        let end = off.checked_add(len)?;
        // (the mirror's end is the pages' that nobody can read)
        if end > self.mirror() - (n + 1) * self.page {
            return None;
        }
        let in_mirror = self.mirror() + off..self.mirror() + end;
        let has_room = [off..end, in_mirror]
            .into_iter()
            .all(|part| self.bytes.has_room(&mut taken.parts, part));
        if !has_room {
            return None;
        }
        let tables = Tables {
            at: taken.tables.take(tables)?,
            left: tables,
        };
        let slot = taken.slots.take(size_of::<Slot>())?;
        taken.addresses = end;
        // SAFETY: zeros of its own at a multiple of 8, which are such a slot, and which only atomic operations change.
        let slot = unsafe { &*(slot as *const Slot) };
        slot.off.store(off, Relaxed);
        // (counted last: whoever finds it counted finds where it begins)
        self.n.fetch_add(1, Release);
        Some((off, slot, tables))
    }

    /// How far behind a place of a region the one is that it has in the mirror.
    #[inline]
    pub(crate) fn mirror(&self) -> usize {
        self.len / 2
    }

    /// Where the page lies that nobody can ever read, of the region that has `slot`.
    pub(crate) fn never(&self, slot: &Slot) -> usize {
        let i = (core::ptr::from_ref(slot).addr() - self.slots) / size_of::<Slot>();
        self.len - (i + 1) * self.page
    }

    /// The slots of all regions, in the order of their addresses.
    pub(crate) fn slots(&self) -> &[Slot] {
        // SAFETY: so many were taken one after the other, each as [`Memory::take`] says.
        unsafe { core::slice::from_raw_parts(self.slots as *const Slot, self.n.load(Acquire)) }
    }

    /// The region that has the place `off` of the memory, and the page that this is in: none where it's the one that nobody can ever read. `None` where no region has it: an
    /// address that nobody was given.
    pub(crate) fn region_at(&self, off: usize) -> Option<(&'static Region, Option<usize>)> {
        let slots = self.slots();
        let (page, from_end) = (off / self.page, (self.len - 1 - off) / self.page);
        let (slot, page) = match slots.get(from_end) {
            Some(slot) => (slot, None),
            None => {
                let off = off % self.mirror();
                let i = slots.partition_point(|slot| slot.off.load(Relaxed) <= off);
                (slots.get(i.checked_sub(1)?)?, Some(page))
            }
        };
        // SAFETY: null, or a region that's never freed ([`Region::open`]).
        let region = unsafe { slot.region.load(Acquire).as_ref() }?;
        page.is_none_or(|page| region.has(page))
            .then_some((region, page))
    }

    #[inline]
    pub(crate) fn base(&self) -> usize {
        self.base
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn page(&self) -> usize {
        self.page
    }

    /// Where `addr` is in it.
    #[inline]
    pub(crate) fn offset(&self, addr: usize) -> Option<usize> {
        let off = addr.wrapping_sub(self.base);
        (off < self.len).then_some(off)
    }

    /// Puts `bytes`, whole pages, at `off`, where nobody can read yet, or where the same bytes are. Whether the system did.
    pub(crate) fn write(&self, off: usize, bytes: &[u8]) -> bool {
        self.bytes.write(off, bytes)
    }

    /// Lets everybody read the `len` bytes at `off`, whole pages that were written. Whether the system did.
    pub(crate) fn let_read(&self, off: usize, len: usize) -> bool {
        self.bytes.let_read(off, len)
    }
}

/// What's left of a region's part of the tables' memory: zeros, the region's alone.
pub(crate) struct Tables {
    at: usize,
    left: usize,
}

impl Tables {
    /// `n` numbers of it.
    pub(crate) fn numbers(&mut self, n: usize) -> &'static [AtomicU64] {
        let (at, len) = (self.at, 8 * n);
        self.left = self
            .left
            .checked_sub(len)
            .expect("as much as was asked for");
        self.at += len;
        // SAFETY: its own memory, zeros at a multiple of 8, which nobody else has and which is never given back; only atomic operations change it from now on.
        unsafe { core::slice::from_raw_parts(at as *const AtomicU64, n) }
    }
}

/// For tests alone, before anything is made late: the process's memory as if the system gave pages of `page` bytes, or such as it gives if those are larger. Other machines have such of 16 and of 64 KiB.
#[cfg(any(test, feature = "testing"))]
pub fn with_pages_of(page: usize) {
    let page = page.max(late::least());
    assert!(page.is_power_of_two() && page <= AT_ONCE);
    let made = MEMORY.get_or_init(|| Memory::new(page));
    assert_eq!(made.as_ref().map(Memory::page), Some(page));
}

/// How many threads make pages at once; another one waits for one of them.
const MOST: usize = 256;
/// How often it looks whether one is through, 50 microseconds apart: a minute.
const LOOKS: usize = 1_200_000;

/// The rooms in which pages are made. One is there from the start, so that whoever has an address gets its page.
pub(crate) struct Rooms {
    rooms: Box<[Kept]>,
    /// For how many numbers a room has addresses beside the pages.
    beside: usize,
}

/// How many of them can be written at first: for where the texts and the numbers are that the objects of [`AT_ONCE`] bytes refer to, and for nearly all terms.
const NUMBERS: usize = AT_ONCE / size_of::<u32>();

struct Kept {
    /// Where it is: 0 where there's none yet.
    at: AtomicUsize,
    /// How many numbers can be written there ([`Room::grows`]).
    numbers: AtomicUsize,
    /// Whose it is: the number of the process of the thread that has it, or 0. (A process that forks has its rooms as they were,
    /// and none of the threads that had them.)
    whose: AtomicU32,
}

impl Rooms {
    fn new(beside: usize) -> Option<Rooms> {
        let none = |_| Kept {
            at: AtomicUsize::new(0),
            numbers: AtomicUsize::new(NUMBERS),
            whose: AtomicU32::new(0),
        };
        let rooms = Rooms {
            rooms: (0..MOST).map(none).collect(),
            beside,
        };
        rooms.rooms[0].at.store(rooms.made()?, Release);
        Some(rooms)
    }

    /// Addresses for all of it, and what can be written at first. (A system may count what somebody could write, whether he does or not: of a large library's numbers that's gigabytes for each room.)
    fn made(&self) -> Option<usize> {
        let (len, first) = (2 * AT_ONCE + 4 * self.beside, 2 * AT_ONCE + 4 * NUMBERS);
        let at = pages::reserve(len)?;
        pages::is_sparse(at, len);
        // SAFETY: new addresses, which nobody has yet.
        unsafe {
            let is_there = pages::let_write(at, first);
            if !is_there {
                pages::free(at, len);
            }
            is_there.then_some(at)
        }
    }

    /// A room, this thread's until it's dropped. No thread asks for a second one. `None` where none is free for a minute: there's no
    /// memory for one more.
    pub(crate) fn take(&self) -> Option<Room<'_>> {
        let me = std::process::id();
        for _ in 0..LOOKS {
            for room in &self.rooms {
                let whose = room.whose.load(Relaxed);
                if whose == me
                    || room
                        .whose
                        .compare_exchange(whose, me, AcqRel, Relaxed)
                        .is_err()
                {
                    continue;
                }
                let at = match room.at.load(Relaxed) {
                    0 => self.made(),
                    at => Some(at),
                };
                if let Some(at) = at {
                    room.at.store(at, Relaxed);
                    return Some(Room {
                        of: room,
                        at,
                        beside: self.beside,
                    });
                }
                // (no memory for one more: one of those there will be free again)
                room.whose.store(0, Release);
            }
            std::thread::sleep(std::time::Duration::from_micros(50));
        }
        None
    }
}

/// Room for pages that are made together, for those of a text that they refer to, and for numbers.
pub(crate) struct Room<'a> {
    of: &'a Kept,
    at: usize,
    beside: usize,
}

/// The parts of a [`Room`]: each its holder's alone.
pub(crate) struct Parts<'a> {
    pub(crate) pages: &'a mut [u8],
    /// For those that they refer to.
    pub(crate) beside: &'a mut [u8],
    pub(crate) numbers: &'a mut [u32],
}

impl Room<'_> {
    /// Its parts, as they were left.
    pub(crate) fn parts(&mut self) -> Parts<'_> {
        const LEN: usize = AT_ONCE;
        // SAFETY: the room's own memory, this thread's alone while it has it: twice `LEN` bytes, and behind them so many numbers of 4
        // bytes at a page's start that can be written; any bytes are such numbers.
        unsafe {
            let at = self.at as *mut u8;
            let numbers = self.of.numbers.load(Relaxed);
            Parts {
                pages: core::slice::from_raw_parts_mut(at, LEN),
                beside: core::slice::from_raw_parts_mut(at.add(LEN), LEN),
                numbers: core::slice::from_raw_parts_mut(at.add(2 * LEN).cast(), numbers),
            }
        }
    }

    /// Whether there's room for twice as many numbers now: all that a term of the pack can need at the most.
    pub(crate) fn grows(&mut self) -> bool {
        let there = self.of.numbers.load(Relaxed);
        let more = there.min(self.beside - there);
        // SAFETY: whole pages of the room's own addresses, this thread's alone while it has it, right behind those that can be written.
        let grows =
            more > 0 && unsafe { pages::let_write(self.at + 2 * AT_ONCE + 4 * there, 4 * more) };
        if grows {
            self.of.numbers.store(there + more, Relaxed);
        }
        grows
    }
}

impl Drop for Room<'_> {
    fn drop(&mut self) {
        self.of.whose.store(0, Release);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR83: what was written is there once it may be read, and the pages beside it can't be. Whoever takes addresses later has later ones.
    #[test]
    fn a_page_is_read_once_it_is_let() {
        let m = Memory::of_the_process().unwrap();
        let page = m.page();
        let (off, slot, mut tables) = m.take(3 * page, 8 * 5).unwrap();
        let numbers = tables.numbers(5);
        assert!(numbers.iter().all(|n| n.swap(7, Relaxed) == 0));
        let at = m.base() + off;
        assert!(late::is_late(at) && late::is_late(at + 3 * page - 1));
        assert_eq!(m.offset(at + 5), Some(off + 5));
        assert_eq!(m.offset(m.base().wrapping_sub(1)), None);
        assert!(m.region_at(off).is_none() && slot.region.load(Relaxed).is_null());
        assert!(m.write(off + page, &vec![7; page]) && m.let_read(off + page, page));
        // SAFETY: a page of the test's own that can be read.
        let seen = unsafe { core::slice::from_raw_parts((at + page) as *const u8, page) };
        assert!(seen.iter().all(|&b| b == 7));
        let can_be_read = |i: usize| late::can_be_read(at + i * page);
        assert_eq!([0, 1, 2].map(can_be_read), [false, true, false]);
        let (next, other, mut more) = m.take(page, 1 << 21).unwrap();
        assert!(next >= off + 3 * page && next % page == 0);
        let never = [slot, other].map(|slot| m.never(slot));
        assert!(never[1] < never[0] && never.iter().all(|at| at % page == 0 && *at < m.len));
        assert!(never[1] > m.mirror() + next + page);
        let more = more.numbers(1 << 18);
        assert!(more.iter().all(|n| n.load(Relaxed) == 0), "nobody else's");
        assert!(numbers.iter().all(|n| n.load(Relaxed) == 7));
        let slots = m.slots();
        assert!(slots.is_sorted_by_key(|slot| slot.off.load(Relaxed)) && slots.len() >= 2);
    }

    /// A room has more numbers each time that somebody needs more, up to all that it has addresses for; what was there is there still, and those that come are zeros.
    #[test]
    fn a_room_grows() {
        let all = 5 * NUMBERS;
        let rooms = Rooms::new(all).unwrap();
        let mut room = rooms.take().unwrap();
        for there in [NUMBERS, 2 * NUMBERS, 4 * NUMBERS, all] {
            let parts = room.parts();
            assert_eq!(parts.numbers.len(), there);
            let (first, more) = parts.numbers.split_at_mut(there / 2);
            assert!(there == NUMBERS || first.iter().all(|n| *n == 7));
            assert!(there == all || more.iter().all(|n| *n == 0));
            parts.numbers.fill(7);
            assert_eq!(room.grows(), there < all);
        }
        drop(room);
        // (whoever has it next has them all)
        assert_eq!(rooms.take().unwrap().parts().numbers.len(), all);
    }

    /// A room is one thread's at a time.
    #[test]
    fn a_room_is_one_threads() {
        let (rooms, began) = (Rooms::new(NUMBERS).unwrap(), AtomicUsize::new(0));
        slean_base::sync::scope(|s| {
            // (more than there are rooms)
            for t in 0..MOST as u32 + 50 {
                let (rooms, began) = (&rooms, &began);
                s.spawn(move || {
                    began.fetch_add(1, Relaxed);
                    for _ in 0..2 {
                        let mut room = rooms.take().unwrap();
                        let parts = room.parts();
                        let (pages, beside) =
                            (parts.pages.chunks_mut(4), parts.beside.chunks_mut(4));
                        pages
                            .chain(beside)
                            .for_each(|four| four.copy_from_slice(&t.to_ne_bytes()));
                        parts.numbers.fill(t);
                        std::thread::yield_now();
                        let parts = room.parts();
                        let (pages, beside) = (parts.pages.chunks(4), parts.beside.chunks(4));
                        assert!(pages.chain(beside).all(|four| four == t.to_ne_bytes()));
                        assert!(parts.numbers.iter().all(|&n| n == t));
                    }
                });
            }
        });
        assert_eq!(began.into_inner(), MOST + 50);
        // (those of another process's threads are nobody's)
        rooms.rooms.iter().for_each(|r| r.whose.store(1, Relaxed));
        assert!(rooms.take().is_some());
    }
}
