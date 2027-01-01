//! The memory of all regions: addresses that nobody can read, and below them a file in memory, by whose descriptor a page gets its bytes before anybody can read it;
//! the tables of what's known of the regions' rows and pages; and the rooms where pages are made. The process has one of each, so that a region costs a part of them
//! and nothing of its own: there may be thousands. Everything here but what makes them may be called in a signal handler.

// System calls: mappings, a file in memory.
#![allow(unsafe_code)]

use crate::region::Region;
use crate::words::Words;
use core::ffi::c_void;
use slean_base::file::Place;
use slean_base::sync::{Mutex, OnceLock};
use slean_os::{late, pages};
use std::fs::File;
use std::os::fd::{AsRawFd as _, FromRawFd as _};
use std::os::unix::fs::FileExt as _;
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
    file: File,
    /// Which file that is.
    which: Place,
    /// The process that made it has this mark, and none that came out of it by a `fork` ([`Memory::is_own`]).
    mark: slean_os::fork::Mark,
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
                .checked_next_multiple_of(page_size())?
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

/// `len` bytes of new memory, zeros, few of which are ever written, far from each other. It's never given back.
fn new_memory(len: usize) -> Option<usize> {
    let at = pages::new(len)?;
    pages::is_sparse(at, len);
    Some(at)
}

fn which(file: &File) -> Option<Place> {
    Place::of(&slean_base::file::of_open(file).ok()?)
}

impl Memory {
    /// The process's one, made now if it isn't there. `None` where the system gives no room, or a limit of the user's is in the way.
    pub(crate) fn of_the_process() -> Option<&'static Memory> {
        MEMORY.get_or_init(|| Memory::new(page_size())).as_ref()
    }

    /// Whether the calling process made it. One that came out of another by a `fork`, and goes on, has the same file, and gives out addresses by itself: so it has no region of its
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
        // (`ulimit -f`: a write past it ends the process)
        if !may_write(room.len) {
            return None;
        }
        // SAFETY: a new descriptor, whose only owner this is. The mapping takes the place of the process's late memory, in which nobody has an address yet.
        let file = unsafe {
            // (some systems refuse one that a program could be run from, and older ones don't know the word for that)
            let made = |besides| {
                slean_os::older_c::memfd_create(c"slean-terms", libc::MFD_CLOEXEC | besides)
            };
            let file = match made(libc::MFD_NOEXEC_SEAL) {
                -1 => made(0),
                file => file,
            };
            if file < 0 {
                return None;
            }
            let file = File::from_raw_fd(file);
            // (it takes memory where something is written)
            file.set_len(room.len as u64).ok()?;
            let flags = libc::MAP_SHARED | libc::MAP_NORESERVE | libc::MAP_FIXED;
            let (at, fd) = (room.at as *mut c_void, file.as_raw_fd());
            if libc::mmap(at, room.len, libc::PROT_NONE, flags, fd, 0) == libc::MAP_FAILED {
                return None;
            }
            // (as for all of the late memory: a dump would have all of it, also what was never read)
            pages::is_in_no_dump(room.at, room.len);
            file
        };
        // (a row's word has 8 bytes and 2 bits there, and its object 32 bytes of addresses at least)
        let tables = Grows::new(room.len / 2)?;
        // (and no region is shorter than a page)
        let slots = Grows::new(room.len / 2 / page * size_of::<Slot>())?;
        let words = new_memory(room.len / page)?;
        // SAFETY: new memory, zeros, a byte for each page; from here on only atomic operations change it.
        let words =
            unsafe { core::slice::from_raw_parts(words as *const AtomicU8, room.len / page) };
        Some(Memory {
            base: room.at,
            len: room.len,
            which: which(&file)?,
            mark: slean_os::fork::Mark::new()?,
            file,
            page,
            words: Words::new(words),
            slots: slots.at,
            n: AtomicUsize::new(0),
            taken: Mutex::new(Taken {
                addresses: 0,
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

    /// How many bytes the system gives a page.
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
        assert!(
            off % self.page == 0 && bytes.len() % self.page == 0 && off + bytes.len() <= self.len
        );
        // (a library that closes descriptors by their number may have closed this one, and another file has the number by now)
        if which(&self.file) != Some(self.which) {
            return false;
        }
        let mut done = 0;
        while done < bytes.len() {
            // (no signal but one ends the call before its time, and that one ends the process)
            match self.file.write_at(&bytes[done..], (off + done) as u64) {
                Ok(n) if n > 0 => done += n,
                _ => return false,
            }
        }
        true
    }

    /// Lets everybody read the `len` bytes at `off`, whole pages that were written. Whether the system did.
    pub(crate) fn let_read(&self, off: usize, len: usize) -> bool {
        assert!(off % self.page == 0 && len % self.page == 0 && off + len <= self.len);
        let at = (self.base + off) as *mut c_void;
        // SAFETY: whole pages of its own mapping. Nobody writes there: it was never writable, and isn't now.
        unsafe { libc::mprotect(at, len, libc::PROT_READ) == 0 }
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

fn page_size() -> usize {
    slean_os::page_size()
}

/// For tests alone, before anything is made late: the process's memory as if the system gave pages of `page` bytes. Other machines have such of 16 and of 64 KiB.
#[cfg(any(test, feature = "testing"))]
pub fn with_pages_of(page: usize) {
    assert!(page.is_power_of_two() && page >= page_size() && page <= AT_ONCE);
    let made = MEMORY.get_or_init(|| Memory::new(page));
    assert_eq!(made.as_ref().map(Memory::page), Some(page));
}

/// Whether a file of this process's may have `len` bytes.
fn may_write(len: usize) -> bool {
    // SAFETY: `getrlimit` fills in the plain structure that it's given.
    unsafe {
        let mut limit: libc::rlimit = core::mem::zeroed();
        libc::getrlimit(libc::RLIMIT_FSIZE, &mut limit) == 0
            && (limit.rlim_cur == libc::RLIM_INFINITY || limit.rlim_cur >= len as libc::rlim_t)
    }
}

/// How many threads make pages at once; another one waits for one of them.
const MOST: usize = 256;
/// How often it looks whether one is through, 50 microseconds apart: a minute.
const LOOKS: usize = 1_200_000;

/// The rooms in which pages are made. One is there from the start, so that whoever has an address gets its page.
pub(crate) struct Rooms {
    rooms: [Kept; MOST],
    /// How many numbers there's room for beside the pages.
    beside: usize,
}

struct Kept {
    /// Where it is: 0 where there's none yet.
    at: AtomicUsize,
    /// Whose it is: the number of the process of the thread that has it, or 0. (A process that forks has its rooms as they were,
    /// and none of the threads that had them.)
    whose: AtomicU32,
}

impl Rooms {
    fn new(beside: usize) -> Option<Rooms> {
        let none = || Kept {
            at: AtomicUsize::new(0),
            whose: AtomicU32::new(0),
        };
        let rooms = Rooms {
            rooms: core::array::from_fn(|_| none()),
            beside,
        };
        rooms.rooms[0].at.store(rooms.made()?, Release);
        Some(rooms)
    }

    fn made(&self) -> Option<usize> {
        new_memory(2 * AT_ONCE + 4 * self.beside)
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
        // SAFETY: the room's own memory, this thread's alone while it has it: twice `LEN` bytes, and behind them `beside` numbers of 4
        // bytes at a page's start; any bytes are such numbers.
        unsafe {
            let at = self.at as *mut u8;
            Parts {
                pages: core::slice::from_raw_parts_mut(at, LEN),
                beside: core::slice::from_raw_parts_mut(at.add(LEN), LEN),
                numbers: core::slice::from_raw_parts_mut(at.add(2 * LEN).cast(), self.beside),
            }
        }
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
        // (the system says "bad address" for the others, without a signal)
        let read = |i: usize| {
            let (mut ends, at) = ([0; 2], (at + i * page) as *const c_void);
            // SAFETY: a pipe of the test's own; the system reads at `at`, or says that it can't.
            unsafe {
                assert_eq!(libc::pipe(ends.as_mut_ptr()), 0);
                let n = libc::write(ends[1], at, 8);
                ends.iter().for_each(|&end| assert_eq!(libc::close(end), 0));
                n
            }
        };
        assert_eq!([0, 1, 2].map(read), [-1, 8, -1]);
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

    /// A descriptor that somebody else has closed, and that's another file's by now: that one is left alone.
    #[test]
    fn another_file_at_the_descriptor_is_left_alone() {
        let own =
            std::env::temp_dir().join(format!("slean-late-not-the-memorys-{}", std::process::id()));
        std::fs::write(&own, "mine").unwrap();
        let another = File::options().write(true).open(&own).unwrap();
        // (the process's own memory is other tests' too)
        let which = which(&another).unwrap();
        let taken = Taken {
            addresses: 0,
            tables: Grows::new(1).unwrap(),
            slots: Grows::new(1).unwrap(),
        };
        let page = page_size();
        let m = Memory {
            base: 0,
            len: page,
            words: Words::new(&[]),
            file: File::open("/dev/null").unwrap(),
            which,
            mark: slean_os::fork::Mark::new().unwrap(),
            page,
            slots: 8,
            n: AtomicUsize::new(0),
            taken: Mutex::new(taken),
            rooms: [const { OnceLock::new() }; 48],
            ranges: 0,
        };
        assert!(!m.write(0, &vec![1; page]));
        assert_eq!(std::fs::read(&own).unwrap(), b"mine");
        std::fs::remove_file(own).unwrap();
    }

    /// A room is one thread's at a time.
    #[test]
    fn a_room_is_one_threads() {
        let rooms = Rooms::new(5).unwrap();
        slean_base::sync::scope(|s| {
            for t in 0..2 * MOST as u8 {
                let rooms = &rooms;
                s.spawn(move || {
                    for _ in 0..20 {
                        let mut room = rooms.take().unwrap();
                        let parts = room.parts();
                        parts.pages.fill(t);
                        parts.beside.fill(t);
                        parts.numbers.fill(t.into());
                        std::thread::yield_now();
                        let parts = room.parts();
                        assert!(parts.pages.iter().chain(&*parts.beside).all(|&b| b == t));
                        assert_eq!(parts.numbers, [u32::from(t); 5]);
                    }
                });
            }
        });
        // (those of another process's threads are nobody's)
        rooms.rooms.iter().for_each(|r| r.whose.store(1, Relaxed));
        assert!(rooms.take().is_some());
    }
}
