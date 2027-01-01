//! Memory that this process shares with programs that it starts, and with the one that takes its place: what one writes there the others read, and it stays when one of them is gone. There's no name
//! that would be left behind: once nobody has it any more, it's gone.
//!
//! On Linux and macOS a program gets it with the process's file for it, which has the same number there ([`crate::start::goes_along`]), and is told which one that is ([`Shared::name`]). (Linux would
//! let it open the file by this process's number, but macOS lets nobody.) On Windows, where a program inherits what any program may inherit, it has a name that's drawn, and whoever is told that has it.

/// Some of it, zeros at first, which takes memory where somebody writes. This process has it until it ends.
#[derive(Clone, Copy, Debug)]
pub struct Shared {
    /// Where it is, from a page's start on.
    pub at: usize,
    known: imp::Known,
}

impl Shared {
    /// `len` new bytes. `None` where the system refuses, or a limit is in the way. (No program that's started meanwhile gets it.)
    pub fn new(len: usize) -> Option<Shared> {
        imp::new(len)
    }

    /// What the program is told of it that is to have it ([`Shared::of`]).
    pub fn name(&self) -> String {
        self.known.name()
    }

    /// The `len` bytes whose [name](Shared::name) this process was told, in a program that they went along with. `None` where they didn't, or nobody has them any more.
    pub fn of(name: &str, len: usize) -> Option<Shared> {
        imp::of(name, len)
    }

    /// The process's file for it, which a program has to have open that is to have it: none on Windows.
    pub fn file(&self) -> Option<core::ffi::c_int> {
        self.known.file()
    }

    /// Has the program have it that `command` starts, if that's told its name.
    pub fn goes_along_with(&self, command: &mut std::process::Command) {
        self.known.goes_along_with(command);
    }
}

/// A number that nobody else has: never 0, which new memory has.
fn drawn() -> u64 {
    use std::hash::BuildHasher as _;
    std::hash::RandomState::new().hash_one(std::process::id()) | 1
}

#[cfg(unix)]
mod imp {
    use super::Shared;
    use core::ffi::{c_int, c_void};
    use core::sync::atomic::{AtomicU64, Ordering::SeqCst};

    #[derive(Clone, Copy, Debug)]
    pub struct Known {
        /// The file that it's of. No program has it but one that it goes along with.
        file: c_int,
        /// A number drawn for it, which lies in a page before it, too: so nobody takes another file for it.
        drawn: u64,
    }

    /// (The file is made as one that nobody inherits, on both systems.)
    pub fn new(len: usize) -> Option<Shared> {
        let file = crate::twice::new_file(c"slean-given");
        let drawn = super::drawn();
        let made = || {
            if !crate::twice::has_room(file, whole(len)) {
                return None;
            }
            let head = crate::pages::of_file(file, whole(len), true)?;
            word(head).store(drawn, SeqCst);
            Some(at(head, Known { file, drawn }))
        };
        made().or_else(|| {
            // SAFETY: the file that was made here, if there's one, which nobody else has.
            unsafe { libc::close(file) };
            None
        })
    }

    fn at(head: usize, known: Known) -> Shared {
        let at = head + crate::page_size();
        Shared { at, known }
    }

    impl Known {
        pub fn name(&self) -> String {
            format!("{}-{:x}", self.file, self.drawn)
        }

        pub fn file(&self) -> Option<c_int> {
            Some(self.file)
        }

        pub fn goes_along_with(&self, command: &mut std::process::Command) {
            let file = self.file;
            let goes_along = move || {
                crate::start::goes_along(file);
                Ok(())
            };
            // SAFETY: a single system call: no lock, no memory taken.
            unsafe { std::os::unix::process::CommandExt::pre_exec(command, goes_along) };
        }
    }

    pub fn of(name: &str, len: usize) -> Option<Shared> {
        let (file, drawn) = name.split_once('-')?;
        let (file, drawn) = (file.parse().ok()?, u64::from_str_radix(drawn, 16).ok()?);
        let its = at(is_it(file, len, drawn)?, Known { file, drawn });
        crate::start::stays(file);
        Some(its)
    }

    /// How long the file is of `len` bytes: a page with the drawn number, and them, in whole pages.
    fn whole(len: usize) -> usize {
        let page = crate::page_size();
        page + len.next_multiple_of(page)
    }

    fn word(head: usize) -> &'static AtomicU64 {
        // SAFETY: the first page of memory that stays: a number, whatever its bits are.
        unsafe { &*(head as *const AtomicU64) }
    }

    /// Where this process has the open `file` now, if that's one of `len` bytes with the number `drawn`. (Nothing is written before that's known.)
    fn is_it(file: c_int, len: usize, drawn: u64) -> Option<usize> {
        // SAFETY: a plain C struct that's filled in, and read.
        let is_long = unsafe {
            let mut stat: libc::stat = core::mem::zeroed();
            libc::fstat(file, &mut stat) == 0
                && usize::try_from(stat.st_size).is_ok_and(|n| n >= whole(len))
        };
        let head = is_long.then(|| crate::pages::of_file(file, whole(len), true))??;
        if word(head).load(SeqCst) == drawn {
            return Some(head);
        }
        // SAFETY: what was mapped just now, which nobody else has.
        unsafe { libc::munmap(head as *mut c_void, whole(len)) };
        None
    }
}

#[cfg(windows)]
mod imp {
    use super::Shared;
    use std::os::windows::ffi::OsStrExt as _;
    use windows_sys::Win32::Foundation::{
        CloseHandle, ERROR_ALREADY_EXISTS, GetLastError, HANDLE, INVALID_HANDLE_VALUE,
    };
    use windows_sys::Win32::System::Memory as mem;

    const BOTH: u32 = mem::FILE_MAP_READ | mem::FILE_MAP_WRITE;

    /// The numbers that its name has.
    #[derive(Clone, Copy, Debug)]
    pub struct Known([u64; 2]);

    impl Known {
        pub fn name(&self) -> String {
            format!("{:016x}{:016x}", self.0[0], self.0[1])
        }

        pub fn file(&self) -> Option<core::ffi::c_int> {
            None
        }

        /// (By its name it's found by whoever knows that.)
        pub fn goes_along_with(&self, _: &mut std::process::Command) {}

        /// The same as Windows has it: among the names of the user's session.
        fn full(&self) -> Vec<u16> {
            let name = format!("Local\\slean-{}\0", self.name());
            std::ffi::OsStr::new(&name).encode_wide().collect()
        }

        /// It with the memory of the section `open`, which stays open for good: its name is there for as long as somebody has it open.
        fn at(self, open: HANDLE, len: usize) -> Option<Shared> {
            if open.is_null() {
                return None;
            }
            // SAFETY: a section that this process has open, `len` bytes of which are asked for: refused where it has fewer.
            let at = unsafe { mem::MapViewOfFile(open, BOTH, 0, 0, len) }.Value;
            if at.is_null() {
                // SAFETY: opened for this call alone.
                unsafe { CloseHandle(open) };
                return None;
            }
            Some(Shared {
                at: at.addr(),
                known: self,
            })
        }
    }

    pub fn new(len: usize) -> Option<Shared> {
        let known = Known([super::drawn(), super::drawn()]);
        let (high, low) = ((len as u64 >> 32) as u32, len as u32);
        // SAFETY: a new section of the system's own memory, by a name that ends with a 0. (One that's there already is somebody else's.)
        unsafe {
            let name = known.full();
            let how = mem::PAGE_READWRITE;
            let none = core::ptr::null();
            let open =
                mem::CreateFileMappingW(INVALID_HANDLE_VALUE, none, how, high, low, name.as_ptr());
            if GetLastError() == ERROR_ALREADY_EXISTS {
                CloseHandle(open);
                return None;
            }
            known.at(open, len)
        }
    }

    pub fn of(name: &str, len: usize) -> Option<Shared> {
        let (first, second) = name.split_at_checked(16)?;
        let number = |s| u64::from_str_radix(s, 16).ok();
        let known = Known([number(first)?, number(second)?]);
        // SAFETY: a question by a name that ends with a 0.
        let open = unsafe { mem::OpenFileMappingW(BOTH, 0, known.full().as_ptr()) };
        known.at(open, len)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sync::atomic::{AtomicU64, Ordering::SeqCst};
    use std::process::Command;

    const LEN: usize = 100_000;

    fn first(its: &Shared) -> &'static AtomicU64 {
        // SAFETY: memory that stays: a number, whatever its bits are.
        unsafe { &*(its.at as *const AtomicU64) }
    }

    fn this_test(test: &str) -> Command {
        let mut it = Command::new(std::env::current_exe().unwrap());
        it.args(["--exact", &format!("shared::tests::{test}")]);
        it
    }

    /// spec 044 FR41: a program that the memory goes along with reads what this process wrote there, and this one what the program writes, also once that has ended. Where it didn't go along, or
    /// another file has its number, it's not there, and nothing is written. (On Windows it goes along by its name alone.)
    #[test]
    fn a_program_shares_the_memory_that_goes_along_with_it() {
        const NAME: &str = "SHARED_MEMORY_TEST";
        const FOUND: i32 = 3;
        if let Ok(name) = std::env::var(NAME) {
            let its = Shared::of(&name, LEN);
            if let Some(its) = &its {
                assert_eq!(first(its).swap(8, SeqCst), 7);
            }
            std::process::exit(if its.is_some() { FOUND } else { 0 });
        }
        let its = Shared::new(LEN).unwrap();
        let start = |name: String, goes_along: bool| {
            first(&its).store(7, SeqCst);
            let mut it = this_test("a_program_shares_the_memory_that_goes_along_with_it");
            if goes_along {
                its.goes_along_with(&mut it);
            }
            let code = it.env(NAME, name).output().unwrap().status.code();
            (code, first(&its).load(SeqCst))
        };
        assert_eq!(start(its.name(), true), (Some(FOUND), 8));
        let by_its_name = [(Some(0), 7), (Some(FOUND), 8)][usize::from(cfg!(windows))];
        assert_eq!(start(its.name(), false), by_its_name);
        assert_eq!(start(its.name() + "0", true), (Some(0), 7));
        assert_eq!(start("x".into(), true), (Some(0), 7));
        // (less than what's asked for)
        assert!(Shared::of(&Shared::new(1).unwrap().name(), LEN).is_none());
    }

    /// spec 044 FR51: the program that takes this process's place has the memory, too, by the same name.
    #[test]
    #[cfg(unix)]
    fn the_program_that_takes_a_process_s_place_has_its_memory() {
        const NAME: &str = "MEMORY_THAT_STAYS_TEST";
        let this = || this_test("the_program_that_takes_a_process_s_place_has_its_memory");
        match std::env::var(NAME) {
            Err(_) => {
                let code = this().env(NAME, "first").output().unwrap().status.code();
                assert_eq!(code, Some(5));
            }
            Ok(name) if name == "first" => {
                let its = Shared::new(LEN).unwrap();
                first(&its).store(7, SeqCst);
                crate::start::goes_along(its.file().unwrap());
                let e = std::os::unix::process::CommandExt::exec(this().env(NAME, its.name()));
                panic!("{e}");
            }
            Ok(name) => {
                let its = Shared::of(&name, LEN).expect("it went along");
                assert_eq!(first(&its).load(SeqCst), 7);
                assert_eq!(its.name(), name);
                std::process::exit(5);
            }
        }
    }
}
