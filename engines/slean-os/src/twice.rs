//! Memory that the process has twice: at one place everybody reads it and nobody can write, and what's written at the other one is there as well, at once. For what's filled when somebody first asks
//! for it, and is read-only for all others before and after (spec 003 FR33): to open a page for the one who writes, and to close it behind him, are two calls each time that all threads wait for.

/// `len` bytes of it, zeros, whole pages.
#[derive(Clone, Copy, Debug)]
pub struct Twice {
    /// Where it's read.
    pub reads: usize,
    /// Where it's written.
    pub writes: usize,
}

impl Twice {
    /// Nobody writes between the bytes `from` and `to` of it for a while, whole pages: where that's done the process has them no longer, until somebody does. What was written stays.
    ///
    /// # Safety
    /// It's what [`twice`] gave, or [`Twice::is_copied`] has made of that, and these pages are within it.
    pub unsafe fn rests(&self, from: usize, to: usize) {
        // (memory that's in no file has one place)
        if self.writes == self.reads {
            return;
        }
        // SAFETY: the caller's contract: pages of the file that this memory is of.
        unsafe { crate::pages::rest(self.writes + from, to - from) };
    }

    /// The first `used` of these `len` bytes as they are, for a process that's about to come out of this one by a `fork` ([`Twice::is_copied`]). `None` where it has its own by itself, or where the
    /// system gives no memory.
    #[cfg(unix)]
    pub fn copied(&self, len: usize, used: usize) -> Option<Copied> {
        if self.writes == self.reads {
            return None;
        }
        self.copied_to_a_file(len, used)
            .or_else(|| self.copied_to_memory(len, used))
    }

    /// No process comes out of another one there ([`crate::fork::around`]).
    #[cfg(windows)]
    pub fn copied(&self, _: usize, _: usize) -> Option<Copied> {
        None
    }

    /// # Safety
    /// As on the other systems.
    #[cfg(windows)]
    pub unsafe fn is_copied(&mut self, copied: &Copied) -> bool {
        match *copied {}
    }

    #[cfg(unix)]
    fn copied_to_a_file(&self, len: usize, used: usize) -> Option<Copied> {
        let copied = Copied {
            file: new_file(c"slean-given"),
            at: 0,
            len,
            used,
        };
        if !has_room(copied.file, len) {
            return None;
        }
        let to = crate::pages::of_file(copied.file, len, true)?;
        // SAFETY: new memory, as long as this, and all that this call was given.
        unsafe {
            core::ptr::copy_nonoverlapping(self.reads as *const u8, to as *mut u8, used);
            crate::pages::free(to, len);
        }
        Some(copied)
    }

    /// (where no file can be had: the process has as many open as it may)
    #[cfg(unix)]
    fn copied_to_memory(&self, len: usize, used: usize) -> Option<Copied> {
        let at = crate::pages::new(len)?;
        // SAFETY: new memory, as long as this.
        unsafe { core::ptr::copy_nonoverlapping(self.reads as *const u8, at as *mut u8, used) };
        Some(Copied {
            file: -1,
            at,
            len,
            used,
        })
    }

    /// In the new process: it has what was `copied` at the same place to read from now on, for itself. Whether that's so. (Nothing is allocated for it and no lock is taken. Of a copy in memory
    /// the bytes can be written where they're read.)
    ///
    /// # Safety
    /// `copied` was made of this. No other thread is there yet.
    #[cfg(unix)]
    pub unsafe fn is_copied(&mut self, copied: &Copied) -> bool {
        use crate::pages::{Access, in_place};
        // SAFETY: mappings that take the place of this memory's, which the caller alone has.
        unsafe {
            if copied.file >= 0 {
                let file = Some(copied.file);
                return in_place(self.reads, copied.len, file, Access::Reads)
                    && in_place(self.writes, copied.len, file, Access::Writes);
            }
            if !in_place(self.reads, copied.len, None, Access::Writes) {
                return false;
            }
            core::ptr::copy_nonoverlapping(
                copied.at as *const u8,
                self.reads as *mut u8,
                copied.used,
            );
            crate::pages::free(self.writes, copied.len);
            self.writes = self.reads;
        }
        true
    }
}

/// See [`Twice::copied`].
#[cfg(unix)]
pub struct Copied {
    /// The file that has the bytes, or below 0: then they're in memory, at `at`.
    file: libc::c_int,
    at: usize,
    len: usize,
    used: usize,
}

/// See [`Twice::copied`].
#[cfg(windows)]
pub enum Copied {}

#[cfg(unix)]
impl Drop for Copied {
    fn drop(&mut self) {
        // SAFETY: its own file, or its own memory.
        unsafe {
            if self.file >= 0 {
                libc::close(self.file);
            } else if self.at != 0 {
                crate::pages::free(self.at, self.len);
            }
        }
    }
}

/// `len` new bytes, whole pages, which take memory where somebody writes. They're never given back. `None` where the system refuses.
///
/// A process that comes out of this one by a `fork` and goes on has the same bytes, unless it gets its own ([`Twice::copied`]).
pub fn twice(len: usize) -> Option<Twice> {
    // SAFETY: new memory, which nobody has yet.
    unsafe { of_the_system(len) }
}

#[cfg(unix)]
unsafe fn of_the_system(len: usize) -> Option<Twice> {
    // SAFETY: a new file, which nobody else has.
    unsafe { of_a_file(new_file(c"slean-given"), len) }
}

/// The descriptor of a new file in memory, which has nothing in it; below 0 where there's none. (Linux says what it's `called` among the process's mappings.)
#[cfg(target_os = "linux")]
pub(crate) fn new_file(called: &core::ffi::CStr) -> libc::c_int {
    // (some systems refuse one that a program could be run from, and older ones don't know the word for that)
    let made = |besides| crate::older_c::memfd_create(called, libc::MFD_CLOEXEC | besides);
    match made(libc::MFD_NOEXEC_SEAL) {
        -1 => made(0),
        file => file,
    }
}

#[cfg(target_vendor = "apple")]
pub(crate) fn new_file(_: &core::ffi::CStr) -> libc::c_int {
    use core::sync::atomic::{AtomicU32, Ordering::Relaxed};
    use std::io::Write as _;
    static NTH: AtomicU32 = AtomicU32::new(0);
    // (31 bytes at most, and nothing is allocated)
    let mut name = [0u8; 32];
    if write!(
        &mut name[..31],
        "/slean.{}.{}",
        std::process::id(),
        NTH.fetch_add(1, Relaxed)
    )
    .is_err()
    {
        return -1;
    }
    // SAFETY: a new object in memory by a name that nobody has, which goes at once.
    unsafe {
        let name = name.as_ptr().cast();
        let how = libc::O_RDWR | libc::O_CREAT | libc::O_EXCL;
        let file = libc::shm_open(name, how, 0o600 as libc::c_uint);
        if file >= 0 {
            libc::shm_unlink(name);
        }
        file
    }
}

/// Whether the new `file` is `len` bytes long now.
#[cfg(unix)]
pub(crate) fn has_room(file: libc::c_int, len: usize) -> bool {
    if file < 0 {
        return false;
    }
    // SAFETY: a question about a limit, and the caller's own file.
    unsafe {
        // (`ulimit -f`: a file that would get longer than that ends the process)
        let mut limit: libc::rlimit = core::mem::zeroed();
        libc::getrlimit(libc::RLIMIT_FSIZE, &mut limit) == 0
            && (limit.rlim_cur == libc::RLIM_INFINITY || limit.rlim_cur >= len as libc::rlim_t)
            && libc::ftruncate(file, len as libc::off_t) == 0
    }
}

/// The open `file`, which is nobody's yet and has nothing in it, `len` bytes long and mapped twice. It's closed then.
#[cfg(unix)]
unsafe fn of_a_file(file: libc::c_int, len: usize) -> Option<Twice> {
    if file < 0 {
        return None;
    }
    let both = || {
        use crate::pages::{free, of_file};
        if !has_room(file, len) {
            return None;
        }
        let reads = of_file(file, len, false)?;
        let Some(writes) = of_file(file, len, true) else {
            // SAFETY: what was just given, which nobody has.
            unsafe { free(reads, len) };
            return None;
        };
        Some(Twice { reads, writes })
    };
    let both = both();
    // SAFETY: the caller's descriptor, which nobody else has.
    unsafe { libc::close(file) };
    both
}

#[cfg(windows)]
unsafe fn of_the_system(len: usize) -> Option<Twice> {
    use windows_sys::Win32::Foundation::{CloseHandle, INVALID_HANDLE_VALUE};
    use windows_sys::Win32::System::Memory as mem;
    // SAFETY: a new section of the system's own memory, and new views of it. The views keep it.
    unsafe {
        let (high, low) = ((len as u64 >> 32) as u32, len as u32);
        let (none, no_name) = (core::ptr::null(), core::ptr::null());
        let file = mem::CreateFileMappingW(
            INVALID_HANDLE_VALUE,
            none,
            mem::PAGE_READWRITE,
            high,
            low,
            no_name,
        );
        if file.is_null() {
            return None;
        }
        let map = |access| {
            let at = mem::MapViewOfFile(file, access, 0, 0, len).Value;
            (!at.is_null()).then_some(at)
        };
        let both = || {
            let reads = map(mem::FILE_MAP_READ)?;
            let Some(writes) = map(mem::FILE_MAP_WRITE) else {
                mem::UnmapViewOfFile(mem::MEMORY_MAPPED_VIEW_ADDRESS { Value: reads });
                return None;
            };
            Some(Twice {
                reads: reads as usize,
                writes: writes as usize,
            })
        };
        let both = both();
        CloseHandle(file);
        both
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A copy has the bytes that were there when it was made, at the same place, and what's written then is the copy's alone.
    #[test]
    #[cfg(unix)]
    fn a_copy_is_at_the_same_place_and_its_own() {
        let page = crate::page_size();
        for in_memory in [false, true] {
            let mut its = twice(4 * page).unwrap();
            // SAFETY: a place in the memory, which this test alone has.
            let write = |its: &Twice, i: usize, x: u64| unsafe {
                ((its.writes + 8 * i) as *mut u64).write_volatile(x)
            };
            // SAFETY: as above.
            let read = |its: &Twice, i: usize| unsafe {
                ((its.reads + 8 * i) as *const u64).read_volatile()
            };
            write(&its, 1, 5);
            let copied = match in_memory {
                false => its.copied(4 * page, 2 * page).unwrap(),
                true => its.copied_to_memory(4 * page, 2 * page).unwrap(),
            };
            assert_eq!(copied.file < 0, in_memory);
            write(&its, 1, 6);
            write(&its, 2, 7);
            let before = its.reads;
            // SAFETY: a copy of it, and nobody else has it.
            assert!(unsafe { its.is_copied(&copied) });
            drop(copied);
            assert_eq!((its.reads, read(&its, 1), read(&its, 2)), (before, 5, 0));
            write(&its, 3 * page / 8, 8);
            assert_eq!((read(&its, 1), read(&its, 3 * page / 8)), (5, 8));
        }
    }

    /// What's written at one place is read at the other, and nobody can write there.
    #[test]
    fn what_is_written_at_one_place_is_read_at_the_other() {
        let page = crate::page_size();
        let its = twice(4 * page).unwrap();
        for i in (0..4 * page).step_by(8) {
            let (reads, writes) = ((its.reads + i) as *const u64, (its.writes + i) as *mut u64);
            // SAFETY: within both, and nobody else has them.
            unsafe {
                assert_eq!(reads.read_volatile(), 0);
                writes.write_volatile(i as u64 + 1);
                assert_eq!(reads.read_volatile(), i as u64 + 1);
            }
        }
        // SAFETY: two of its four pages.
        unsafe { its.rests(page, 3 * page) };
        // SAFETY: as above.
        assert!(
            (0..4 * page).step_by(8).all(|i| unsafe {
                ((its.reads + i) as *const u64).read_volatile()
            } == i as u64 + 1)
        );
        #[cfg(target_os = "linux")]
        {
            let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
            let access = |at: usize| {
                let of = maps
                    .lines()
                    .find(|line| line.starts_with(&format!("{at:x}-")))
                    .unwrap();
                of.split(' ').nth(1).unwrap().to_owned()
            };
            assert_eq!(
                (access(its.reads), access(its.writes)),
                ("r--s".into(), "rw-s".into())
            );
        }
    }
}
