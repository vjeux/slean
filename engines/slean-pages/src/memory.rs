//! The memory of a region: addresses that nobody can read, and below them a file in memory, by whose descriptor a page gets
//! its bytes before anybody can read it; and where a page is made. Everything here but what makes them may be called in a signal
//! handler.

// System calls: mappings, a file in memory.
#![allow(unsafe_code)]

use core::ffi::c_void;
use slean_base::file::Place;
use slean_os::late;
use std::fs::File;
use std::os::fd::{AsRawFd as _, FromRawFd as _};
use std::os::unix::fs::FileExt as _;
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering::*};

/// How many bytes the system gives a page.
pub(crate) const PAGE: usize = 4096;

/// A region's memory. It's never given back: whoever has an address may read there as long as the process lives.
pub(crate) struct Memory {
    base: usize,
    len: usize,
    file: File,
    /// Which file that is.
    which: Option<Place>,
}

fn which(file: &File) -> Option<Place> {
    Place::of(&file.metadata().ok()?)
}

impl Memory {
    /// `len` bytes that nobody can read yet, in the process's late memory ([`late::room`]). `None` where there's none left, or a
    /// limit of the user's would be passed (`ulimit -f`: a write past it ends the process).
    pub(crate) fn new(len: usize) -> Option<Memory> {
        static TAKEN: AtomicUsize = AtomicUsize::new(0);
        let len = len.next_multiple_of(PAGE);
        let room = late::room()?;
        if len == 0 || len > room.len || !may_write(len) || page_size() != PAGE {
            return None;
        }
        let from = TAKEN.fetch_add(len, SeqCst).min(room.len);
        if from + len > room.len {
            return None;
        }
        let base = room.at + from;
        // SAFETY: a new descriptor, whose only owner this is. The mapping takes the place of a part of the process's late memory,
        // which was given to nobody before.
        unsafe {
            // (some systems refuse one that a program could be run from, and older ones don't know the word for that)
            let made =
                |besides| libc::memfd_create(c"slean-terms".as_ptr(), libc::MFD_CLOEXEC | besides);
            let file = match made(libc::MFD_NOEXEC_SEAL) {
                -1 => made(0),
                file => file,
            };
            if file < 0 {
                return None;
            }
            let file = File::from_raw_fd(file);
            file.set_len(len as u64).ok()?;
            let flags = libc::MAP_SHARED | libc::MAP_NORESERVE | libc::MAP_FIXED;
            let at = base as *mut c_void;
            if libc::mmap(at, len, libc::PROT_NONE, flags, file.as_raw_fd(), 0) == libc::MAP_FAILED
            {
                return None;
            }
            // (as for all of the late memory: a dump would have all of it, also what was never read)
            libc::madvise(at, len, libc::MADV_DONTDUMP);
            let which = Some(which(&file)?);
            Some(Memory {
                base,
                len,
                file,
                which,
            })
        }
    }

    #[inline]
    pub(crate) fn base(&self) -> usize {
        self.base
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Where `addr` is in it.
    #[inline]
    pub(crate) fn offset(&self, addr: usize) -> Option<usize> {
        let off = addr.wrapping_sub(self.base);
        (off < self.len).then_some(off)
    }

    /// Puts `bytes`, whole pages, at `off`, where nobody can read yet, or where the same bytes are. Whether the system did.
    pub(crate) fn write(&self, off: usize, bytes: &[u8]) -> bool {
        assert!(off % PAGE == 0 && bytes.len() % PAGE == 0 && off + bytes.len() <= self.len);
        // (a library that closes descriptors by their number may have closed this one, and another file has the number by now)
        if which(&self.file) != self.which {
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
        assert!(off % PAGE == 0 && len % PAGE == 0 && off + len <= self.len);
        let at = (self.base + off) as *mut c_void;
        // SAFETY: whole pages of the region's own mapping. Nobody writes there: it was never writable, and isn't now.
        unsafe { libc::mprotect(at, len, libc::PROT_READ) == 0 }
    }
}

fn page_size() -> usize {
    slean_os::page_size()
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

/// Memory of the process's own that's zeros at first, until this is dropped. The system gives it none until it's written.
pub(crate) struct Zeros {
    at: *mut u8,
    len: usize,
}

// SAFETY: plain memory, which every thread may read and write as its users say.
unsafe impl Send for Zeros {}
// SAFETY: as above.
unsafe impl Sync for Zeros {}

impl Zeros {
    /// `len` bytes, at a page's start. `None` where the system refuses.
    fn new(len: usize) -> Option<Zeros> {
        let len = len.max(1);
        // SAFETY: new memory of the process's own.
        unsafe {
            let at = libc::mmap(
                core::ptr::null_mut(),
                len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            );
            if at == libc::MAP_FAILED {
                return None;
            }
            // (few of its pages are ever written, far from each other)
            libc::madvise(at, len, libc::MADV_NOHUGEPAGE);
            Some(Zeros { at: at.cast(), len })
        }
    }

    /// Room for `n` numbers.
    pub(crate) fn numbers(n: usize) -> Option<Zeros> {
        Zeros::new(n.checked_mul(size_of::<AtomicU64>())?)
    }

    /// Room for `n` small ones.
    pub(crate) fn bytes(n: usize) -> Option<Zeros> {
        Zeros::new(n)
    }

    #[inline]
    pub(crate) fn as_numbers(&self) -> &[AtomicU64] {
        // SAFETY: its own memory at a page's start, zeros or what atomic writes have left there.
        unsafe { core::slice::from_raw_parts(self.at.cast(), self.len / 8) }
    }

    #[inline]
    pub(crate) fn as_bytes(&self) -> &[AtomicU8] {
        // SAFETY: as above.
        unsafe { core::slice::from_raw_parts(self.at.cast(), self.len) }
    }
}

impl Drop for Zeros {
    fn drop(&mut self) {
        // SAFETY: its own mapping, which nobody has any more.
        unsafe { libc::munmap(self.at.cast(), self.len) };
    }
}

/// How many threads make pages at once; another one waits for one of them.
const MOST: usize = 32;
/// How often it looks whether one is through, 50 microseconds apart: a minute.
const LOOKS: usize = 1_200_000;

/// The rooms in which a region's pages are made. One is there from the start, so that whoever has an address gets its page.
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
    pub(crate) fn new(beside: usize) -> Option<Rooms> {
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
        let made = Zeros::new(2 * crate::region::TOGETHER * PAGE + 4 * self.beside)?;
        Some(core::mem::ManuallyDrop::new(made).at as usize)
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
    pub(crate) texts: &'a mut [u8],
    pub(crate) numbers: &'a mut [u32],
}

impl Room<'_> {
    /// Its parts, as they were left.
    pub(crate) fn parts(&mut self) -> Parts<'_> {
        const LEN: usize = crate::region::TOGETHER * PAGE;
        // SAFETY: the room's own memory, this thread's alone while it has it: twice `LEN` bytes, and behind them `beside` numbers of 4
        // bytes at a page's start; any bytes are such numbers.
        unsafe {
            let at = self.at as *mut u8;
            Parts {
                pages: core::slice::from_raw_parts_mut(at, LEN),
                texts: core::slice::from_raw_parts_mut(at.add(LEN), LEN),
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

    /// spec 017 FR83: what was written is there once it may be read, and the pages beside it can't be.
    #[test]
    fn a_page_is_read_once_it_is_let() {
        let m = Memory::new(3 * PAGE).unwrap();
        assert!(late::is_late(m.base()) && late::is_late(m.base() + m.len() - 1));
        assert_eq!(m.offset(m.base() + 5), Some(5));
        let beside = [m.base() + m.len(), m.base().wrapping_sub(1)];
        assert_eq!(beside.map(|a| m.offset(a)), [None, None]);
        assert!(m.write(PAGE, &[7; PAGE]) && m.let_read(PAGE, PAGE));
        // SAFETY: a page of the test's own that can be read.
        let seen = unsafe { core::slice::from_raw_parts((m.base() + PAGE) as *const u8, PAGE) };
        assert!(seen.iter().all(|&b| b == 7));
        // (the system says "bad address" for the others, without a signal)
        let read = |page: usize| {
            let (mut ends, at) = ([0; 2], (m.base() + page * PAGE) as *const c_void);
            // SAFETY: a pipe of the test's own; the system reads at `at`, or says that it can't.
            unsafe {
                assert_eq!(libc::pipe(ends.as_mut_ptr()), 0);
                let n = libc::write(ends[1], at, 8);
                ends.iter().for_each(|&end| assert_eq!(libc::close(end), 0));
                n
            }
        };
        assert_eq!([0, 1, 2].map(read), [-1, 8, -1]);
        // A descriptor that somebody else has closed, and that's another file's by now: that one is left alone.
        let own =
            std::env::temp_dir().join(format!("slean-late-not-the-memorys-{}", std::process::id()));
        std::fs::write(&own, "mine").unwrap();
        let another = File::options().write(true).open(&own).unwrap();
        // SAFETY: descriptors of the test's own.
        let same = unsafe { libc::dup2(another.as_raw_fd(), m.file.as_raw_fd()) };
        assert!(same == m.file.as_raw_fd() && !m.write(0, &[1; PAGE]));
        assert_eq!(std::fs::read(&own).unwrap(), b"mine");
        std::fs::remove_file(own).unwrap();
        let other = Memory::new(1).unwrap();
        assert!(other.base() >= m.base() + m.len() || other.base() + other.len() <= m.base());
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
                        parts.texts.fill(t);
                        parts.numbers.fill(t.into());
                        std::thread::yield_now();
                        let parts = room.parts();
                        assert!(parts.pages.iter().chain(&*parts.texts).all(|&b| b == t));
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
