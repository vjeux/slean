//! The programs that this process has started and needs: it reads what they print, or waits for their end. They're in a list by which a thread can end them that may take no lock and no memory.

use core::sync::atomic::{AtomicIsize, Ordering};

/// What a program is known by to the process that has started it: on Linux and macOS its number, which is its own until somebody has waited for it; on Windows its handle.
#[cfg(unix)]
pub type Known = libc::pid_t;
/// As on the other systems.
#[cfg(windows)]
pub type Known = windows_sys::Win32::Foundation::HANDLE;

/// How many the list has room for. One that has no place there isn't ended with the others.
const PLACES: usize = 1024;

/// The list.
pub struct Programs([Place; PLACES]);

struct Place {
    /// What its program is known by; 0 for a free place, and [`TAKEN`] for one that's filled or emptied at this moment.
    known: AtomicIsize,
    /// What it's asked about by, which stays its own as long as it's here.
    own: AtomicIsize,
}

const TAKEN: isize = -1;

impl Default for Programs {
    fn default() -> Programs {
        Programs::new()
    }
}

impl Programs {
    pub const fn new() -> Programs {
        Programs(
            [const {
                Place {
                    known: AtomicIsize::new(0),
                    own: AtomicIsize::new(0),
                }
            }; PLACES],
        )
    }

    /// `its` is one of them, if it wasn't before.
    pub fn takes(&self, its: Known) {
        let its = its as isize;
        let is_there = |p: &Place| p.known.load(Ordering::Acquire) == its;
        if self.0.iter().any(is_there) {
            return;
        }
        let Some(own) = imp::own(its) else { return };
        let is_free = |p: &&Place| {
            let took = p
                .known
                .compare_exchange(0, TAKEN, Ordering::AcqRel, Ordering::Relaxed);
            took.is_ok()
        };
        match self.0.iter().find(is_free) {
            Some(p) => {
                p.own.store(own, Ordering::Release);
                p.known.store(its, Ordering::Release);
            }
            None => imp::let_go(own),
        }
    }

    /// `its` is none of them any more: what it's known by can be another's soon.
    pub fn lets_go(&self, its: Known) {
        for p in &self.0 {
            let its = its as isize;
            let took = p
                .known
                .compare_exchange(its, TAKEN, Ordering::AcqRel, Ordering::Relaxed);
            if took.is_ok() {
                imp::let_go(p.own.load(Ordering::Acquire));
                p.known.store(0, Ordering::Release);
            }
        }
    }

    /// Those that go on.
    fn all(&self) -> impl Iterator<Item = isize> {
        let its = |p: &Place| match p.known.load(Ordering::Acquire) {
            0 | TAKEN => None,
            _ => Some(p.own.load(Ordering::Acquire)),
        };
        self.0
            .iter()
            .filter_map(its)
            .filter(|&own| !imp::has_ended(own, false))
    }

    /// Whether one of them goes on.
    pub fn any_goes_on(&self) -> bool {
        self.all().next().is_some()
    }

    /// Has each of them end: Linux and macOS tell it so, Windows ends it.
    pub fn end(&self) {
        self.all().for_each(imp::end);
    }
}

/// This process goes on in another one's place ([`crate::next`]), whose programs are its own by now, on Linux and macOS. Nobody waits for those that have ended. So they're done with here, before this process starts one itself.
pub fn those_that_ended_before_go() {
    // SAFETY: how they ended nobody wants to know.
    #[cfg(unix)]
    while unsafe { libc::waitpid(-1, core::ptr::null_mut(), libc::WNOHANG) } > 0 {}
}

/// Ends the program with the number `id` at once, whatever it's at: one that this process has started, and that nobody has waited for yet, so that the number is still its own. It ends as [`crate::KILLED`].
pub fn kill(id: u32) {
    #[cfg(unix)]
    // SAFETY: a signal to a child of this process.
    unsafe {
        // (fits: a process's number)
        libc::kill(id as libc::pid_t, libc::SIGKILL)
    };
    #[cfg(windows)]
    // SAFETY: a handle of its own for the process, closed here.
    unsafe {
        use windows_sys::Win32::System::Threading as threads;
        let its = threads::OpenProcess(threads::PROCESS_TERMINATE, 0, id);
        if !its.is_null() {
            threads::TerminateProcess(its, crate::KILLED as u32);
            windows_sys::Win32::Foundation::CloseHandle(its);
        }
    }
}

/// Whether the program has ended; with `waits`, once it has. What it's known by stays its own, for whoever asks how it ended.
pub fn has_ended(its: Known, waits: bool) -> bool {
    imp::has_ended(its as isize, waits)
}

#[cfg(unix)]
mod imp {
    use std::io::Error;

    pub fn own(its: isize) -> Option<isize> {
        Some(its)
    }

    pub fn let_go(_: isize) {}

    pub fn has_ended(own: isize, waits: bool) -> bool {
        let pid = own as libc::pid_t;
        let flags = libc::WEXITED | libc::WNOWAIT | if waits { 0 } else { libc::WNOHANG };
        // SAFETY: `waitid` writes the local, plain bytes.
        unsafe {
            let mut info: libc::siginfo_t = core::mem::zeroed();
            // (fits: a process's number)
            while libc::waitid(libc::P_PID, pid as libc::id_t, &mut info, flags) != 0 {
                if Error::last_os_error().raw_os_error() != Some(libc::EINTR) {
                    // (somebody else has waited for it)
                    return true;
                }
            }
            info.si_pid() == pid
        }
    }

    pub fn end(own: isize) {
        // SAFETY: a signal to a child of this process that nobody has waited for.
        unsafe { libc::kill(own as libc::pid_t, libc::SIGTERM) };
    }
}

#[cfg(windows)]
mod imp {
    use core::ptr::null_mut;
    use windows_sys::Win32::Foundation as f;
    use windows_sys::Win32::System::Threading as threads;

    /// (The other one is closed as soon as nobody wants to know of the program any more, and its number is another's then.)
    pub fn own(its: isize) -> Option<isize> {
        let mut own = null_mut();
        // SAFETY: a process's open handle, the caller's, and room for one more of it.
        let is_made = unsafe {
            let me = threads::GetCurrentProcess();
            let how = f::DUPLICATE_SAME_ACCESS;
            f::DuplicateHandle(me, its as f::HANDLE, me, &mut own, 0, 0, how) != 0
        };
        is_made.then_some(own as isize)
    }

    pub fn let_go(own: isize) {
        // SAFETY: [`own`]'s, which nobody has any more.
        unsafe { f::CloseHandle(own as f::HANDLE) };
    }

    pub fn has_ended(own: isize, waits: bool) -> bool {
        let at_most = if waits { threads::INFINITE } else { 0 };
        // SAFETY: a question about a process by its handle. (One that isn't open any more gets an error, and says that nobody has to end it.)
        unsafe { threads::WaitForSingleObject(own as f::HANDLE, at_most) != f::WAIT_TIMEOUT }
    }

    pub fn end(own: isize) {
        // SAFETY: as above.
        unsafe { threads::TerminateProcess(own as f::HANDLE, 1) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::{Child, Command, Stdio};

    fn known(child: &Child) -> Known {
        #[cfg(unix)]
        return child.id() as Known;
        #[cfg(windows)]
        std::os::windows::io::AsRawHandle::as_raw_handle(child)
    }

    /// spec 044 FR40: those in the list are ended together, one that was let go of isn't; and one that ended by itself is seen to have, without anybody waiting for it.
    #[test]
    fn those_in_the_list_are_ended_together() {
        const SLEEPS: &str = "SLEEPING_PROGRAM_TEST";
        if let Ok(how) = std::env::var(SLEEPS) {
            if how == "long" {
                std::thread::sleep(core::time::Duration::from_secs(1000));
            }
            return;
        }
        static ALL: Programs = Programs::new();
        let start = |how: &str| {
            Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "programs::tests::those_in_the_list_are_ended_together",
                ])
                .env(SLEEPS, how)
                .stdout(Stdio::null())
                .spawn()
                .unwrap()
        };
        let mut short = start("short");
        ALL.takes(known(&short));
        assert!(has_ended(known(&short), true) && has_ended(known(&short), false));
        assert!(!ALL.any_goes_on());
        assert!(short.wait().unwrap().success());
        ALL.lets_go(known(&short));

        let [mut one, mut other, mut third] = ["long"; 3].map(start);
        for child in [&one, &other, &one, &third] {
            ALL.takes(known(child));
        }
        ALL.lets_go(known(&third));
        assert!(ALL.any_goes_on() && !has_ended(known(&one), false));
        assert_eq!(ALL.all().count(), 2);
        ALL.end();
        assert!(!one.wait().unwrap().success() && !other.wait().unwrap().success());
        assert!(!ALL.any_goes_on() && !has_ended(known(&third), false));
        third.kill().unwrap();
        third.wait().unwrap();
    }
}
