//! The bytes of the late memory: they're written where nobody else can read them, and then everybody may read them where they belong, all at once. So whoever reads there finds nothing yet, or what's to
//! be there, and never half of it.
//!
//! They're in files in memory ([`PIECE`]), one behind the other as they're needed, and each has a second place where it's written. No descriptor is left of them: a program may close all that it has by their
//! numbers, and may limit how long its files get.

use super::Room;
use core::ops::Range;
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};
#[cfg(unix)]
use unix::Mapped as File;
#[cfg(windows)]
use windows::Viewed as File;

/// How many bytes are let at once at least, and whatever is let begins at a multiple of that: a page, and on Windows what the least is that the system puts anywhere by itself (64 KiB).
pub fn least() -> usize {
    #[cfg(unix)]
    {
        crate::page_size()
    }
    #[cfg(windows)]
    // SAFETY: a plain C struct, which the system fills in.
    unsafe {
        use windows_sys::Win32::System::SystemInformation as system;
        let mut info: system::SYSTEM_INFO = core::mem::zeroed();
        system::GetSystemInfo(&mut info);
        info.dwAllocationGranularity as usize
    }
}

/// How long a file is. (One that's as long as all of this memory isn't to be had on macOS and Windows.)
const PIECE: usize = 1 << 28;
/// So many bytes of a file the process may have at both places: the system counts them twice, though they're there once. Then the process has them no longer where they were written, until somebody writes there.
/// (Not with each write: all threads of the process are interrupted for it.)
const MOST_TWICE: usize = PIECE / 64;

/// All bytes of the late memory. What writes and lets them may be called by a signal's handler.
pub struct Bytes {
    room: Room,
    pieces: Box<[Piece]>,
}

struct Piece {
    file: File,
    /// How many bytes were written since the process gave up those that it has twice.
    written: AtomicUsize,
}

/// Whoever has it makes room for more of them ([`Bytes::has_room`]): one at a time.
pub struct Parts(());

/// What of `off..off + len` lies in which piece: the piece's number, where that begins in it, and how long it is.
fn in_pieces(off: usize, len: usize) -> impl Iterator<Item = (usize, usize, usize)> {
    let (mut off, end) = (off, off + len);
    core::iter::from_fn(move || {
        let (piece, from) = (off / PIECE, off % PIECE);
        let len = (PIECE - from).min(end - off);
        off += len;
        (len > 0).then_some((piece, from, len))
    })
}

impl Bytes {
    /// Those of `room`, all of the late memory, in which nobody has an address yet.
    pub fn of(room: Room) -> (Bytes, Parts) {
        let none = |i| Piece {
            file: File::at(room.at + i * PIECE),
            written: AtomicUsize::new(0),
        };
        let pieces = (0..room.len.div_ceil(PIECE)).map(none).collect();
        (Bytes { room, pieces }, Parts(()))
    }

    /// Whether the bytes of `part` can be written from now on. (It takes memory where that's done.)
    pub fn has_room(&self, _: &mut Parts, part: Range<usize>) -> bool {
        assert!(part.start <= part.end && part.end <= self.room.len);
        in_pieces(part.start, part.len()).all(|(i, ..)| self.pieces[i].file.is_made())
    }

    /// `bytes` are those from `off` on, where nobody can read yet, or where the same ones are: as many as a multiple of [`least`]. Whether that's so now.
    pub fn write(&self, off: usize, bytes: &[u8]) -> bool {
        self.is_whole(off, bytes.len());
        let mut left = bytes;
        in_pieces(off, bytes.len()).all(|(i, from, len)| {
            let its = left.split_off(..len).expect("as long as all of them");
            let Piece { file, written } = &self.pieces[i];
            let is_there = file.write(from, its);
            // (of several who come to that now one does it)
            if written.fetch_add(len, Relaxed) + len >= MOST_TWICE
                && written.swap(0, Relaxed) >= MOST_TWICE
            {
                file.rests();
            }
            is_there
        })
    }

    /// Everybody may read the `len` bytes from `off` on, which were written. Whether that's so now.
    pub fn let_read(&self, off: usize, len: usize) -> bool {
        self.is_whole(off, len);
        in_pieces(off, len).all(|(i, from, len)| self.pieces[i].file.let_read(from, len))
    }

    fn is_whole(&self, off: usize, len: usize) {
        let least = least();
        assert!(off % least == 0 && len % least == 0 && off + len <= self.room.len);
    }
}

#[cfg(unix)]
mod unix {
    use super::PIECE;
    use core::sync::atomic::{AtomicUsize, Ordering::Acquire, Ordering::Release};

    pub struct Mapped {
        /// Where it's read.
        at: usize,
        /// Where it's written: 0 where there's no file yet.
        writes: AtomicUsize,
    }

    impl Mapped {
        pub fn at(at: usize) -> Mapped {
            let writes = AtomicUsize::new(0);
            Mapped { at, writes }
        }

        /// (Two at once would each put a file of its own there.)
        pub fn is_made(&self) -> bool {
            self.writes.load(Acquire) != 0 || {
                let writes = mapped_twice(self.at);
                self.writes.store(writes.unwrap_or(0), Release);
                writes.is_some()
            }
        }

        pub fn write(&self, from: usize, bytes: &[u8]) -> bool {
            let writes = self.writes.load(Acquire);
            if writes == 0 {
                return false;
            }
            let to = (writes + from) as *mut u8;
            // SAFETY: a part of the file's own second place, where nobody reads. Whoever writes there at the same time writes the same.
            unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), to, bytes.len()) };
            true
        }

        pub fn let_read(&self, from: usize, len: usize) -> bool {
            let at = (self.at + from) as *mut core::ffi::c_void;
            // SAFETY: whole pages of its own mapping. Nobody writes there: it was never writable, and isn't now.
            unsafe { libc::mprotect(at, len, libc::PROT_READ) == 0 }
        }

        /// (Who writes at this moment writes into the file, whether the process has the page still or gets it again.)
        pub fn rests(&self) {
            let writes = self.writes.load(Acquire);
            if writes != 0 {
                // SAFETY: the file's second place: what was written there is the file's.
                unsafe { crate::pages::rest(writes, PIECE) };
            }
        }
    }

    /// A new file in memory in place of the addresses at `at`, where nobody can read it yet: where it's written. (It's closed again, and what's mapped stays.)
    fn mapped_twice(at: usize) -> Option<usize> {
        use crate::pages::{Access, free, in_place, is_in_no_dump, is_sparse, of_file};
        let file = crate::twice::new_file(c"slean-terms");
        if file < 0 {
            return None;
        }
        let both = || {
            if !crate::twice::has_room(file, PIECE) {
                return None;
            }
            let writes = of_file(file, PIECE, true)?;
            // SAFETY: addresses of the late memory, in which nobody has one yet; and those that this function was just given.
            unsafe {
                if !in_place(at, PIECE, Some(file), Access::Nobody) {
                    free(writes, PIECE);
                    return None;
                }
            }
            for place in [at, writes] {
                // (some systems give such a file 2 MiB for a page that's written alone)
                is_sparse(place, PIECE);
                // (as all of the late memory is: a dump would have all of it, also what was never read)
                is_in_no_dump(place, PIECE);
            }
            Some(writes)
        };
        let both = both();
        // SAFETY: this function's own descriptor.
        unsafe { libc::close(file) };
        both
    }
}

#[cfg(windows)]
mod windows {
    use super::PIECE;
    use core::ffi::c_void;
    use core::sync::atomic::{AtomicUsize, Ordering::Acquire, Ordering::Release};
    use windows_sys::Win32::Foundation::{CloseHandle, HANDLE, INVALID_HANDLE_VALUE};
    use windows_sys::Win32::System::Memory as mem;
    use windows_sys::Win32::System::Threading::GetCurrentProcess;

    /// A section of the system's own memory. (What's in there is memory once somebody has asked for it, part by part.)
    pub struct Viewed {
        /// Where it's read.
        at: usize,
        /// The system's handle for it, and where it's written: 0 where there's none yet.
        section: AtomicUsize,
        writes: AtomicUsize,
    }

    impl Viewed {
        pub fn at(at: usize) -> Viewed {
            Viewed {
                at,
                section: AtomicUsize::new(0),
                writes: AtomicUsize::new(0),
            }
        }

        /// (Two at once would each have a section of its own.)
        pub fn is_made(&self) -> bool {
            if self.writes.load(Acquire) != 0 {
                return true;
            }
            let (high, low) = ((PIECE as u64 >> 32) as u32, PIECE as u32);
            let (none, no_name) = (core::ptr::null(), core::ptr::null());
            let how = mem::PAGE_READWRITE | mem::SEC_RESERVE;
            // SAFETY: a new section, and a new view of it.
            unsafe {
                let section =
                    mem::CreateFileMappingW(INVALID_HANDLE_VALUE, none, how, high, low, no_name);
                if section.is_null() {
                    return false;
                }
                let writes = mem::MapViewOfFile(section, mem::FILE_MAP_WRITE, 0, 0, PIECE).Value;
                if writes.is_null() {
                    CloseHandle(section);
                    return false;
                }
                self.section.store(section.addr(), Release);
                self.writes.store(writes.addr(), Release);
            }
            true
        }

        pub fn write(&self, from: usize, bytes: &[u8]) -> bool {
            let writes = self.writes.load(Acquire);
            if writes == 0 {
                return false;
            }
            let (to, len) = ((writes + from) as *mut c_void, bytes.len());
            // SAFETY: a part of the section's own second place, where nobody reads. Whoever writes there at the same time writes the same.
            unsafe {
                if mem::VirtualAlloc(to, len, mem::MEM_COMMIT, mem::PAGE_READWRITE).is_null() {
                    return false;
                }
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), to.cast(), len);
            }
            true
        }

        /// The bytes that can't be read yet can be from now on. (What lies between two that can is a place by itself, and each view stays as it is.)
        pub fn let_read(&self, from: usize, len: usize) -> bool {
            let section = self.section.load(Acquire) as HANDLE;
            let (mut at, end) = (self.at + from, self.at + from + len);
            let mut before = (0, 0, 0);
            while at < end {
                let Some(its) = place_at(at) else {
                    return false;
                };
                // (that's said from `at` on, and where the place begins that this is in)
                let (begins, behind) = (its.AllocationBase.addr(), (at + its.RegionSize).min(end));
                if its.Type == mem::MEM_MAPPED {
                    at = behind;
                    continue;
                }
                // (where nothing has changed since the last try nobody else was at it: the system refuses)
                let now = (at, begins, its.RegionSize);
                if now == before {
                    return false;
                }
                before = now;
                let (to, len) = (at as *mut c_void, behind - at);
                // (a place can be cut, but not into one that's all of it)
                let is_all = begins == at && its.RegionSize == len;
                let cut = mem::MEM_RELEASE | mem::MEM_PRESERVE_PLACEHOLDER;
                // SAFETY: a part of the late memory where nothing is but addresses, which a view of its own section takes the place of.
                unsafe {
                    if is_all || mem::VirtualFree(to, len, cut) != 0 {
                        let view = mem::MapViewOfFile3(
                            section,
                            GetCurrentProcess(),
                            to,
                            (at - self.at) as u64,
                            len,
                            mem::MEM_REPLACE_PLACEHOLDER,
                            mem::PAGE_READONLY,
                            core::ptr::null_mut(),
                            0,
                        );
                        if !view.Value.is_null() {
                            at = behind;
                        }
                    }
                }
            }
            true
        }

        pub fn rests(&self) {
            let mut at = self.writes.load(Acquire);
            let end = at + PIECE;
            while at != 0 && at < end {
                let Some(its) = place_at(at) else {
                    return;
                };
                if its.State == mem::MEM_COMMIT {
                    // SAFETY: a part of the section's second place: what was written there is the section's.
                    unsafe { crate::pages::rest(at, its.RegionSize) };
                }
                at += its.RegionSize;
            }
        }
    }

    /// What the system says of the addresses from `at` on that are alike.
    fn place_at(at: usize) -> Option<mem::MEMORY_BASIC_INFORMATION> {
        // SAFETY: a plain C struct, which the system fills in.
        unsafe {
            let mut its: mem::MEMORY_BASIC_INFORMATION = core::mem::zeroed();
            let long = mem::VirtualQuery(at as *const c_void, &mut its, size_of_val(&its));
            (long != 0).then_some(its)
        }
    }
}

/// For tests: whether the system can read at `at`. If not it says "bad address", without a signal.
#[cfg(any(test, feature = "testing"))]
pub fn can_be_read(at: usize) -> bool {
    #[cfg(unix)]
    // SAFETY: a pipe of this function's own; the system reads at `at`, or says that it can't.
    unsafe {
        let mut ends = [0; 2];
        assert_eq!(libc::pipe(ends.as_mut_ptr()), 0);
        let n = libc::write(ends[1], at as *const core::ffi::c_void, 8);
        ends.iter().for_each(|end| _ = libc::close(*end));
        n == 8
    }
    #[cfg(windows)]
    // SAFETY: room for the eight bytes, which the system reads at `at`, or says that it can't.
    unsafe {
        use windows_sys::Win32::System::Diagnostics::Debug::ReadProcessMemory;
        use windows_sys::Win32::System::Threading::GetCurrentProcess;
        let (mut to, mut n) = (0u64, 0);
        let to = (&raw mut to).cast();
        ReadProcessMemory(GetCurrentProcess(), at as *const _, to, 8, &mut n) != 0 && n == 8
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The bytes of a room of the test's own, and the least of them that can be let.
    fn some() -> (Room, Bytes, Parts, usize) {
        let room = Room::of(super::super::reserve(32).expect("addresses"));
        let (bytes, parts) = Bytes::of(room);
        (room, bytes, parts, least())
    }

    /// What the `i`-th of the least parts has.
    fn of(i: usize, least: usize) -> Vec<u8> {
        (0..least).map(|at| (i * 7 + at / 8) as u8 | 1).collect()
    }

    /// Whether the `i`-th has that.
    fn is_there(room: Room, i: usize, least: usize) -> bool {
        // SAFETY: bytes of the test's own that can be read, as the system says, and that nobody writes to.
        can_be_read(room.at + i * least)
            && unsafe { core::slice::from_raw_parts((room.at + i * least) as *const u8, least) }
                == of(i, least)
    }

    /// spec 017 FR83: what was written can be read once it's let, and nothing beside it: where a piece ends, too, and between what can be read already, which stays as it is.
    #[test]
    fn bytes_are_there_once_they_are_let() {
        let (room, bytes, mut parts, least) = some();
        let border = PIECE / least;
        for first in [0, border - 2] {
            assert!(bytes.has_room(&mut parts, first * least..(first + 8) * least));
            let lets = |range: Range<usize>| {
                let all: Vec<u8> = range.clone().flat_map(|i| of(i, least)).collect();
                bytes.write(range.start * least, &all)
                    && bytes.let_read(range.start * least, all.len())
            };
            let there = || (0..8).map(|i| is_there(room, first + i, least) as u8);
            assert_eq!(there().sum::<u8>(), 0);
            assert!(lets(first + 1..first + 2) && lets(first + 3..first + 4));
            assert!(there().eq([0, 1, 0, 1, 0, 0, 0, 0]));
            assert!(lets(first..first + 5));
            assert!(there().eq([1, 1, 1, 1, 1, 0, 0, 0]));
            // (once more)
            assert!(lets(first + 1..first + 7));
            assert!(there().eq([1, 1, 1, 1, 1, 1, 1, 0]));
        }
    }

    /// What's written is in memory once, and the system counts nearly all of it once: where pages far from each other are written, too, of which each could get a large one. All of it is there then, whoever has
    /// written while the process gave up the others. (How much of it the process has is the machine's word, and wine says nothing of that.)
    #[test]
    fn what_is_written_is_there_once() {
        if !crate::tests::goes_on_alone("late::bytes::tests::what_is_written_is_there_once") {
            return;
        }
        let (room, bytes, mut parts, least) = some();
        assert!(bytes.has_room(&mut parts, 0..PIECE));
        let own = || crate::held(None).expect("the system says it").own;
        let before = own();
        // (64 MiB, each page by itself, on four threads)
        let many = (64 << 20) / least;
        std::thread::scope(|s| {
            for t in 0..4 {
                let bytes = &bytes;
                s.spawn(move || {
                    for i in (t..many).step_by(4) {
                        let off = i * 4 * least;
                        assert!(bytes.write(off, &of(i, least)) && bytes.let_read(off, least));
                    }
                });
            }
        });
        for i in 0..many {
            // SAFETY: bytes of the test's own that can be read, and that nobody writes to.
            let at = (room.at + i * 4 * least) as *const u8;
            assert!(
                unsafe { core::slice::from_raw_parts(at, least) } == of(i, least),
                "{i}"
            );
        }
        let all = own().saturating_sub(before);
        println!("{} MiB for 64", all >> 20);
        if cfg!(target_os = "linux") {
            assert!((64 << 20..80 << 20).contains(&all), "{all}");
        }
    }

    /// Of threads that let parts of the same bytes at once none is in the other's way.
    #[test]
    fn threads_let_the_same_bytes() {
        let (room, bytes, mut parts, least) = some();
        const MANY: usize = 64;
        assert!(bytes.has_room(&mut parts, 0..MANY * least));
        std::thread::scope(|s| {
            for t in 0..8 {
                let bytes = &bytes;
                s.spawn(move || {
                    for i in (0..MANY).map(|i| (i * (2 * t + 1) + t) % MANY) {
                        let to = (i + 1 + (i + t) % 4).min(MANY);
                        let all: Vec<u8> = (i..to).flat_map(|i| of(i, least)).collect();
                        assert!(bytes.write(i * least, &all), "{i}");
                        assert!(bytes.let_read(i * least, all.len()), "{i} to {to}");
                        assert!((i..to).all(|i| is_there(room, i, least)), "{i} to {to}");
                    }
                });
            }
        });
        assert!((0..MANY).all(|i| is_there(room, i, least)));
        assert!(!can_be_read(room.at + MANY * least));
    }
}
