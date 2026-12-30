//! Memory that this process shares with programs that it starts, and with the one that takes its place: what one writes there the others read, and it stays when one of them is gone. There's no name for it
//! that would be left behind: once nobody has it any more, it's gone.
//!
//! A program gets it with the process's file for it, which has the same number there ([`crate::start::goes_along`]), and is told which one that is ([`Shared::name`]). (Linux would let it open the file by
//! this process's number, but macOS lets nobody.)

use core::ffi::{c_int, c_void};
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};

/// Some of it, zeros at first, which takes memory where somebody writes. This process has it until it ends.
#[derive(Clone, Copy, Debug)]
pub struct Shared {
    /// Where it is, from a page's start on.
    pub at: usize,
    /// The file that it's of. No program has it but one that it goes along with.
    file: c_int,
    /// A number drawn for it, which lies in a page before it, too: so nobody takes another file for it.
    drawn: u64,
}

impl Shared {
    /// `len` new bytes. `None` where the system refuses, or a limit is in the way. (No program that's started meanwhile gets the file: it's made as one that nobody inherits, on both systems.)
    pub fn new(len: usize) -> Option<Shared> {
        use std::hash::BuildHasher as _;
        let file = crate::twice::new_file();
        // (never 0, which a new file has)
        let drawn = std::hash::RandomState::new().hash_one(std::process::id()) | 1;
        let made = || {
            if !crate::twice::has_room(file, whole(len)) {
                return None;
            }
            let head = crate::pages::of_file(file, whole(len), true)?;
            word(head).store(drawn, SeqCst);
            Some(Shared::at(head, file, drawn))
        };
        made().or_else(|| {
            // SAFETY: the file that was made here, if there's one, which nobody else has.
            unsafe { libc::close(file) };
            None
        })
    }

    fn at(head: usize, file: c_int, drawn: u64) -> Shared {
        let at = head + crate::page_size();
        Shared { at, file, drawn }
    }

    /// What the program is told of it that has its file ([`Shared::of`]).
    pub fn name(&self) -> String {
        format!("{}-{:x}", self.file, self.drawn)
    }

    /// The `len` bytes whose [name](Shared::name) this process was told, in a program that they went along with. `None` where they didn't.
    pub fn of(name: &str, len: usize) -> Option<Shared> {
        let (file, drawn) = name.split_once('-')?;
        let (file, drawn) = (file.parse().ok()?, u64::from_str_radix(drawn, 16).ok()?);
        let its = Shared::at(is_it(file, len, drawn)?, file, drawn);
        crate::start::stays(file);
        Some(its)
    }

    /// The process's file for it.
    pub fn file(&self) -> c_int {
        self.file
    }

    /// Has the program have it that `command` starts, if that's told its name.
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    const LEN: usize = 100_000;

    fn first(its: &Shared) -> &'static AtomicU64 {
        word(its.at)
    }

    fn this_test(test: &str) -> Command {
        let mut it = Command::new(std::env::current_exe().unwrap());
        it.args(["--exact", &format!("shared::tests::{test}")]);
        it
    }

    /// spec 044 FR41: a program that the memory goes along with reads what this process wrote there, and this one what the program writes, also once that has ended. Where it didn't go along, or
    /// another file has its number, it's not there, and nothing is written.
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
        assert_eq!(start(its.name(), false), (Some(0), 7));
        assert_eq!(start(its.name() + "0", true), (Some(0), 7));
    }

    /// spec 044 FR51: the program that takes this process's place has the memory, too, by the same name.
    #[test]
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
                crate::start::goes_along(its.file());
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
