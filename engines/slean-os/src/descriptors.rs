//! The C library's descriptors, by which Lean's files, pipes and streams are known. On Linux and macOS they're the system's own. On Windows, whose own are handles, that library has a table of them.
//!
//! One can be [pointed at nowhere](point_at_null) while other threads use it: what it was open on is let go of, and its number stays taken until its owner closes it.

use core::ffi::c_int;
use core::sync::atomic::{AtomicI32, Ordering};

/// A file, a pipe's end or the like, as the system has it.
#[cfg(unix)]
pub type Owned = std::os::fd::OwnedFd;
/// As on the other systems.
#[cfg(windows)]
pub type Owned = std::os::windows::io::OwnedHandle;

/// This process's standard input and output, each as one more file for whoever gets it.
pub fn input_and_output() -> std::io::Result<[std::fs::File; 2]> {
    #[cfg(unix)]
    use std::os::fd::AsFd as _;
    #[cfg(windows)]
    use std::os::windows::io::AsHandle as _;
    let (input, output) = (std::io::stdin(), std::io::stdout());
    #[cfg(unix)]
    let its = [input.as_fd(), output.as_fd()];
    #[cfg(windows)]
    let its = [input.as_handle(), output.as_handle()];
    let [input, output] = its.map(|its| its.try_clone_to_owned());
    Ok([input?.into(), output?.into()])
}

/// An open descriptor, closed when this is dropped.
#[derive(Debug)]
pub struct Descriptor(c_int);

impl Descriptor {
    /// One for what `of` has open. (Windows' C library has room for so many.)
    pub fn of(of: impl Into<Owned>) -> std::io::Result<Descriptor> {
        imp::of(of.into(), false)
    }

    /// The same of a file each write to which goes behind what's there by then.
    pub fn to_append(of: impl Into<Owned>) -> std::io::Result<Descriptor> {
        imp::of(of.into(), true)
    }

    /// Its number, which is its own as long as this is there.
    pub fn number(&self) -> c_int {
        self.0
    }

    /// The same for whoever closes it himself.
    pub fn into_number(self) -> c_int {
        core::mem::ManuallyDrop::new(self).0
    }
}

impl Drop for Descriptor {
    fn drop(&mut self) {
        // SAFETY: this one's own.
        unsafe { imp::lets_go_of(self.0) };
    }
}

/// The descriptor of the null device, open to read and write for as long as the process lives; -1 until somebody has opened it.
static NULL: AtomicI32 = AtomicI32::new(-1);

fn null() -> Option<c_int> {
    let there = NULL.load(Ordering::Acquire);
    if there != -1 {
        return Some(there);
    }
    let mut how = std::fs::File::options();
    let null = how.read(true).write(true).open(crate::files::NULL).ok()?;
    let own = Descriptor::of(null).ok()?;
    match NULL.compare_exchange(-1, own.number(), Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => Some(own.into_number()),
        // (another thread was first, and this one is closed)
        Err(there) => Some(there),
    }
}

/// Opens what [`point_at_null`] needs, before anything runs: a process that has as many files open as it may could not later.
pub fn prepare() {
    null();
}

/// `f`, which reads or writes by the descriptor `fd`, or locks what it's open on, and may wait there for somebody. Whoever [points it at nowhere](point_at_null) doesn't wait for that. So where that may have been, `f` asks before it begins whether it's
/// still to. It takes no memory, and it returns: a thread that stayed there would keep the file open.
pub fn uses<R>(fd: c_int, f: impl FnOnce() -> R) -> R {
    let _in_use = imp::InUse::new(fd);
    f()
}

/// The descriptor `fd`, whoever's it is, is one of the null device from now on: what's read there is at its end, and what's written goes nowhere. What it was open on is closed, unless another one is open on it, too. This takes no memory.
///
/// A thread that [reads or writes there](uses) at this moment goes on with that on Linux; on macOS that ends where it's a pipe or a socket. On Windows it ends with an error, and the thread itself closes the file, as soon as it's done: one that's about to begin
/// does it all the same, and closes the file behind it.
pub fn point_at_null(fd: c_int) {
    if let Some(null) = null() {
        imp::replace(fd, null);
    }
}

/// Writes what the C stream `stream` holds, unless another thread [uses](uses) it: this one doesn't wait for that. This takes no memory.
///
/// # Safety
/// `stream` is an open C stream, and stays open meanwhile.
pub unsafe fn flush(stream: *mut core::ffi::c_void) {
    // SAFETY: the caller's contract.
    unsafe { imp::flush(stream.cast()) }
}

/// Who reads the descriptor `fd` comes to its end at once. (On Linux that's so for a socket alone, and on macOS for a pipe as well: who reads a file there reads on.)
pub fn ends_its_input(fd: c_int) {
    imp::ends_its_input(fd);
}

/// One more handle for what the descriptor `fd` is open on, which a program may have that's started with it.
#[cfg(windows)]
pub fn to_inherit(fd: c_int) -> std::io::Result<Owned> {
    imp::to_inherit(fd)
}

#[cfg(unix)]
mod imp {
    use super::{Descriptor, Owned};
    use core::ffi::c_int;
    use std::os::fd::IntoRawFd as _;

    /// (The system knows of itself how it was opened.)
    pub fn of(file: Owned, _: bool) -> std::io::Result<Descriptor> {
        Ok(Descriptor(file.into_raw_fd()))
    }

    pub unsafe fn lets_go_of(fd: c_int) {
        // SAFETY: the caller's.
        unsafe { libc::close(fd) };
    }

    /// (A descriptor can be replaced while others use it.)
    pub struct InUse;

    impl InUse {
        pub fn new(_: c_int) -> InUse {
            InUse
        }
    }

    /// (One system call on Linux. macOS needs a second one, and a program that's started in between has the null device open.)
    pub fn replace(fd: c_int, with: c_int) {
        // SAFETY: `fd` gets another file in one step, whose owner goes on using the number, and closes it.
        #[cfg(target_os = "linux")]
        unsafe {
            libc::dup3(with, fd, libc::O_CLOEXEC)
        };
        // SAFETY: as above.
        #[cfg(not(target_os = "linux"))]
        unsafe {
            libc::dup2(with, fd);
            libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC)
        };
    }

    pub unsafe fn flush(stream: *mut libc::FILE) {
        unsafe extern "C" {
            fn ftrylockfile(f: *mut libc::FILE) -> c_int;
            fn funlockfile(f: *mut libc::FILE);
        }
        // SAFETY: an open stream (the caller's contract), left only where it was taken here.
        unsafe {
            if ftrylockfile(stream) == 0 {
                libc::fflush(stream);
                funlockfile(stream);
            }
        }
    }

    pub fn ends_its_input(fd: c_int) {
        // SAFETY: a question to the system about a descriptor; it stays open.
        unsafe { libc::shutdown(fd, libc::SHUT_RD) };
    }
}

/// Windows' C library has a lock for each descriptor and each stream, which a thread has while it reads or writes there, however long that takes: to close one or to give it another file waits for that, and it doesn't say whether somebody has one. So who uses
/// one is counted here ([`InUse`]), and whoever closes the file of one that's in use ends what's going on there, and leaves it to the last of them.
///
/// **That none stays open:** a user counts himself, and then asks whether he's still to begin; whoever replaces the descriptor has said before that nobody is, marks it, and then looks at the count. So he finds none, and nobody begins any more, or those that he
/// finds see the mark as they leave.
#[cfg(windows)]
mod imp {
    use super::{Descriptor, Owned};
    use core::ffi::c_int;
    use core::ptr::null_mut;
    use core::sync::atomic::{AtomicU32, Ordering::SeqCst, fence};
    use std::os::windows::io::{AsRawHandle as _, FromRawHandle as _, IntoRawHandle as _};
    use windows_sys::Win32::Foundation as f;
    use windows_sys::Win32::System::IO::CancelIoEx;
    use windows_sys::Win32::System::Threading::GetCurrentProcess;

    unsafe extern "C" {
        fn _open_osfhandle(handle: isize, flags: c_int) -> c_int;
        fn _get_osfhandle(fd: c_int) -> isize;
        fn _dup2(from: c_int, to: c_int) -> c_int;
        fn _close(fd: c_int) -> c_int;
        fn _fileno(f: *mut libc::FILE) -> c_int;
    }
    /// Every byte as it is.
    const O_BINARY: c_int = 0x8000;
    /// To the end, each time.
    const O_APPEND: c_int = 8;

    pub fn of(file: Owned, appends: bool) -> std::io::Result<Descriptor> {
        let handle = file.into_raw_handle();
        let how = if appends {
            O_BINARY | O_APPEND
        } else {
            O_BINARY
        };
        // SAFETY: an open handle, which is the descriptor's from now on; where there's none it's closed.
        unsafe {
            match _open_osfhandle(handle as isize, how) {
                -1 => {
                    f::CloseHandle(handle);
                    Err(std::io::Error::from_raw_os_error(
                        f::ERROR_TOO_MANY_OPEN_FILES as i32,
                    ))
                }
                fd => Ok(Descriptor(fd)),
            }
        }
    }

    pub unsafe fn lets_go_of(fd: c_int) {
        // SAFETY: the caller's.
        unsafe { _close(fd) };
    }

    /// How many descriptors that library can have.
    const MOST: usize = 8192;
    /// How many threads use each, and [`GOES`].
    static USERS: [AtomicU32; MOST] = [const { AtomicU32::new(0) }; MOST];
    /// The last one of them gives it the null device.
    const GOES: u32 = 1 << 31;

    fn users(fd: c_int) -> Option<&'static AtomicU32> {
        USERS.get(usize::try_from(fd).ok()?)
    }

    /// One of the users of a descriptor, until this is dropped.
    pub struct InUse(c_int);

    impl InUse {
        pub fn new(fd: c_int) -> InUse {
            if let Some(its) = users(fd) {
                its.fetch_add(1, SeqCst);
                // (counted before it's asked whether anybody is to begin here)
                fence(SeqCst);
            }
            InUse(fd)
        }
    }

    impl Drop for InUse {
        fn drop(&mut self) {
            if let Some(its) = users(self.0)
                && its.fetch_sub(1, SeqCst) == GOES | 1
                && let Some(null) = super::null()
            {
                gets(self.0, null, its);
            }
        }
    }

    /// The descriptor `fd`, of whose users `its` tells and which nobody uses any more, gets the file of `with`. (It has the locks of both meanwhile. So whoever waited here for a user would keep all others from the null device.)
    fn gets(fd: c_int, with: c_int, its: &AtomicU32) {
        // SAFETY: its owner goes on using the number, and closes it.
        unsafe { _dup2(with, fd) };
        its.fetch_and(!GOES, SeqCst);
    }

    pub fn replace(fd: c_int, with: c_int) {
        let Some(its) = users(fd) else { return };
        // (it was said before this that nobody is to begin any more)
        fence(SeqCst);
        // (before the mark: the last user closes the descriptor's own handle, whose number may be another file's then)
        let theirs = (its.load(SeqCst) != 0).then(|| one_more(fd, false).ok());
        if its.fetch_or(GOES, SeqCst) & !GOES == 0 {
            gets(fd, with, its);
        } else if let Some(theirs) = theirs.flatten() {
            // SAFETY: an open handle: what threads of this process read, write or wait for by it, or by another one of the same file, ends with an error.
            unsafe { CancelIoEx(theirs.as_raw_handle(), null_mut()) };
        }
    }

    /// One more handle for what the descriptor `fd` is open on, which programs may `inherit`.
    fn one_more(fd: c_int, inherit: bool) -> std::io::Result<Owned> {
        let mut own = null_mut();
        // SAFETY: a question about a descriptor, and room for a handle, which nobody else has then.
        unsafe {
            let (me, its) = (GetCurrentProcess(), _get_osfhandle(fd) as f::HANDLE);
            let may = i32::from(inherit);
            match f::DuplicateHandle(me, its, me, &mut own, 0, may, f::DUPLICATE_SAME_ACCESS) {
                0 => Err(std::io::Error::last_os_error()),
                _ => Ok(Owned::from_raw_handle(own)),
            }
        }
    }

    pub fn to_inherit(fd: c_int) -> std::io::Result<Owned> {
        one_more(fd, true)
    }

    pub unsafe fn flush(stream: *mut libc::FILE) {
        // SAFETY: an open stream (the caller's contract).
        unsafe {
            if users(_fileno(stream)).is_none_or(|its| its.load(SeqCst) == 0) {
                libc::fflush(stream);
            }
        }
    }

    /// (For good: a reader that comes later is at the end, too.)
    pub fn ends_its_input(fd: c_int) {
        super::point_at_null(fd);
    }
}
