//! A process that goes on in this one's place, for one that can't go on: the same program, started as this one was. What it needs is made while nothing is wrong; at the end only the system is
//! called, and no memory is taken.
//!
//! On Linux and macOS this process becomes the program once more (`execve`), and keeps its number. Windows has no such call. There a process that this one starts would leave this one waiting for
//! it, with all of its memory and its open files, none of which could be replaced. So whoever has started this one starts the next one, after this one's end: `lake.exe` is a small program
//! (engines/slean-start) that waits for `lean.exe`. The two know each other by memory that the first one has made ([`Starter`]).

use std::ffi::{OsStr, OsString};

/// What this process was started with, for the next one.
pub struct Next(imp::Next);

impl Next {
    /// The next one gets the variables `all`, and one more that begins with `more`, its name and what follows. `starter` is what whoever has started this process has told it of itself
    /// ([`Starter::name`]), on Windows. `None` where nobody can go on in this one's place.
    pub fn new(
        all: impl Iterator<Item = (OsString, OsString)>,
        more: &str,
        starter: Option<&str>,
    ) -> Option<Next> {
        imp::Next::new(all, more, starter).map(Next)
    }

    /// It takes this process's place, and `rest` is the end of its one variable more: at most [`REST`] bytes. It has the files open that this process was started with, and `file`. This returns where
    /// the system refuses. (It isn't called twice, by two threads or by one.)
    pub fn takes_its_place(&self, rest: &[u8], file: Option<core::ffi::c_int>) {
        self.0.takes_its_place(rest, file)
    }
}

/// How long the end of that variable may be.
pub const REST: usize = 32;

/// The variable that tells the program of its starter ([`Starter::name`]).
pub const VARIABLE: &str = "SLEAN_INTERNAL_STARTER";

/// How much memory a starter keeps for what one process leaves to the next one, by a name that it tells both ([`left`]).
pub const LEFT: usize = 4 << 20;

/// The name of the [memory](crate::shared) that `starter`, what this process was told, keeps from one process to the next: [`LEFT`] bytes.
pub fn left(starter: &str) -> Option<&str> {
    Some(starter.split_once(':')?.1)
}

/// The two memories of a program that starts another one, and the next one when that asks for it.
pub struct Starter {
    word: crate::shared::Shared,
    left: crate::shared::Shared,
}

/// How long the word may be: a variable with its name.
const WORD: usize = 4000;

impl Starter {
    pub fn new() -> Option<Starter> {
        use crate::shared::Shared;
        Some(Starter {
            word: Shared::new(WORD + 4)?,
            left: Shared::new(LEFT)?,
        })
    }

    /// What the program is told of it.
    pub fn name(&self) -> String {
        format!("{}:{}", self.word.name(), self.left.name())
    }

    /// Whether the program that has ended wants a next one: the variable that this one is to have more, its name and its value. (It's asked once.)
    pub fn wants_a_next_one(&self) -> Option<(OsString, OsString)> {
        let its = Word::of(&self.word).taken()?;
        let its = str::from_utf8(&its).ok()?;
        let (name, value) = its.split_once('=')?;
        Some((OsStr::new(name).into(), OsStr::new(value).into()))
    }
}

/// The variables of this process, and `more` in the place of those with their names, as Windows wants them for a program that this one starts.
#[cfg(windows)]
pub fn variables_and(more: &[(OsString, OsString)]) -> Vec<u16> {
    let own = std::env::vars_os();
    let own = own.filter(|(name, _)| more.iter().all(|(its, _)| its != name));
    crate::as_one_block(own.chain(more.iter().cloned()))
}

/// The word that a program leaves to its starter: how long it is, and the bytes.
struct Word(&'static core::sync::atomic::AtomicU32, usize);

impl Word {
    fn of(memory: &crate::shared::Shared) -> Word {
        // SAFETY: memory that stays, from a page's start on: a number, whatever its bits are.
        let len = unsafe { &*(memory.at as *const core::sync::atomic::AtomicU32) };
        Word(len, memory.at + 4)
    }

    /// (By the starter, once the program has ended.)
    fn taken(&self) -> Option<Vec<u8>> {
        use core::sync::atomic::Ordering::AcqRel;
        let len = self.0.swap(0, AcqRel) as usize;
        // SAFETY: so many bytes, which nobody writes any more.
        let its = || unsafe { core::slice::from_raw_parts(self.1 as *const u8, len) }.to_vec();
        (1..=WORD).contains(&len).then(its)
    }

    #[cfg(any(windows, test))]
    fn is(&self, parts: &[&[u8]]) -> bool {
        use core::sync::atomic::Ordering::Release;
        let len: usize = parts.iter().map(|p| p.len()).sum();
        let mut to = self.1 as *mut u8;
        if len > WORD {
            return false;
        }
        for part in parts {
            // SAFETY: room for all of them, which this process alone writes.
            unsafe {
                to.copy_from_nonoverlapping(part.as_ptr(), part.len());
                to = to.add(part.len());
            }
        }
        // (fits: as compared)
        self.0.store(len as u32, Release);
        true
    }
}

#[cfg(unix)]
mod imp {
    use super::REST;
    use core::ffi::{c_char, c_int};
    use std::ffi::{CString, OsString};
    use std::os::unix::ffi::OsStringExt as _;

    pub struct Next {
        program: CString,
        /// The addresses of its arguments, texts that are kept for good, and 0.
        args: Vec<usize>,
        /// The same of its variables. The last one is the one more, which has room behind it.
        variables: Vec<usize>,
        /// Where that room begins.
        rest: usize,
        /// The files that this process was started with, besides the first three.
        files: Vec<c_int>,
        /// The signals that the thread had blocked which made this.
        mask: libc::sigset_t,
    }

    impl Next {
        pub fn new(
            all: impl Iterator<Item = (OsString, OsString)>,
            more: &str,
            _: Option<&str>,
        ) -> Option<Next> {
            let text = |s: OsString| CString::new(s.into_vec()).ok();
            let keep = |s: CString| s.into_raw().expose_provenance();
            let program = text(std::env::current_exe().ok()?.into_os_string())?;
            let args = std::env::args_os().filter_map(text).map(keep);
            let variable = |(mut name, value): (OsString, OsString)| {
                name.push("=");
                name.push(value);
                text(name)
            };
            let mut last = more.as_bytes().to_vec();
            last.resize(more.len() + REST + 1, 0);
            let last = last.leak().as_mut_ptr().expose_provenance();
            let variables = all.filter_map(variable).map(keep);
            // (what the process has opened itself is closed when a program starts)
            // SAFETY: a question about a file of this process's.
            let kept =
                |file: &c_int| *file > 2 && unsafe { libc::fcntl(*file, libc::F_GETFD) } == 0;
            let open = crate::start::open_files().ok()?.into_iter();
            // SAFETY: a set of zeros is one; the thread's own mask is read into it.
            let mask = unsafe {
                let mut mask: libc::sigset_t = core::mem::zeroed();
                libc::pthread_sigmask(libc::SIG_SETMASK, core::ptr::null(), &mut mask);
                mask
            };
            Some(Next {
                program,
                args: args.chain([0]).collect(),
                variables: variables.chain([last, 0]).collect(),
                rest: last + more.len(),
                files: open.filter(kept).collect(),
                mask,
            })
        }

        pub fn takes_its_place(&self, rest: &[u8], file: Option<c_int>) {
            let list = |v: &Vec<usize>| v.as_ptr().cast::<*const c_char>();
            // SAFETY: only calls of the system's, on what was made for the process's life. Nobody else writes behind that variable (`Next::takes_its_place`), and there's room, and a 0 behind it.
            unsafe {
                let len = rest.len().min(REST);
                (self.rest as *mut u8).copy_from_nonoverlapping(rest.as_ptr(), len);
                // (only what the process was started with stays open, and that file)
                crate::start::none_goes_along(3);
                for file in self.files.iter().copied().chain(file) {
                    crate::start::goes_along(file);
                }
                // (spec 031 FR149: it's started as this one was)
                crate::start::give_the_limit_back();
                libc::pthread_sigmask(libc::SIG_SETMASK, &self.mask, core::ptr::null_mut());
                libc::execve(
                    self.program.as_ptr(),
                    list(&self.args),
                    list(&self.variables),
                );
            }
        }
    }
}

#[cfg(windows)]
mod imp {
    use super::Word;
    use core::ffi::c_int;
    use std::ffi::OsString;
    use windows_sys::Win32::System::Threading as threads;

    /// (The starter still has all else that it started this process with.)
    pub struct Next {
        word: Word,
        more: Vec<u8>,
    }

    impl Next {
        pub fn new(
            _: impl Iterator<Item = (OsString, OsString)>,
            more: &str,
            starter: Option<&str>,
        ) -> Option<Next> {
            let word = crate::shared::Shared::of(starter?.split_once(':')?.0, super::WORD + 4)?;
            Some(Next {
                word: Word::of(&word),
                more: more.into(),
            })
        }

        pub fn takes_its_place(&self, rest: &[u8], _: Option<c_int>) {
            if self.word.is(&[&self.more, rest]) {
                // SAFETY: this process's own end. (Its exit code is nobody's: the starter waits for the next one's.)
                unsafe { threads::TerminateProcess(threads::GetCurrentProcess(), 1) };
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    /// spec 044 FR51: the next process has this one's arguments, its variables and one more. Here this test's process starts the first one, as a starter does on Windows; on Linux and macOS that one
    /// becomes the next.
    #[test]
    fn the_next_process_has_what_this_one_was_started_with() {
        const WHICH: &str = "NEXT_PROCESS_TEST";
        const TIMES: &str = "NEXT_PROCESS_TIMES";
        if let Some(starter) = std::env::var_os(WHICH) {
            assert_eq!(std::env::var("NEXT_PROCESS_OTHER").unwrap(), "a b");
            let Ok(times) = std::env::var(TIMES) else {
                let next = Next::new(
                    std::env::vars_os(),
                    &format!("{TIMES}=x:"),
                    starter.to_str(),
                );
                next.unwrap().takes_its_place(b"12", None);
                unreachable!("the system refuses")
            };
            assert_eq!(times, "x:12");
            std::process::exit(7);
        }
        let starter = Starter::new().unwrap();
        let start = |more: Option<(OsString, OsString)>| {
            Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "next::tests::the_next_process_has_what_this_one_was_started_with",
                ])
                .env(WHICH, starter.name())
                .env("NEXT_PROCESS_OTHER", "a b")
                .envs(more)
                .output()
                .unwrap()
        };
        let mut out = start(None);
        assert!(left(&starter.name()).is_some());
        if let Some(more) = starter.wants_a_next_one() {
            assert!(cfg!(windows) && starter.wants_a_next_one().is_none());
            out = start(Some(more));
        }
        assert_eq!(out.status.code(), Some(7), "{out:?}");
        assert!(starter.wants_a_next_one().is_none());
    }

    /// A word that has no room is none, and one without a value neither.
    #[test]
    fn a_word_is_whole_or_none() {
        let starter = Starter::new().unwrap();
        let word = Word::of(&starter.word);
        assert!(word.is(&[b"NAME=va", b"lue"]));
        assert_eq!(
            starter.wants_a_next_one().unwrap(),
            ("NAME".into(), "value".into())
        );
        assert!(!word.is(&[&[b'x'; WORD + 1]]) && starter.wants_a_next_one().is_none());
        assert!(word.is(&[b"NAME"]) && starter.wants_a_next_one().is_none());
    }
}
