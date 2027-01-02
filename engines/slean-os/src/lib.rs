//! What only the operating system can say, as plain numbers. slean-base, slean-ir and the runtime all ask, and the
//! first two hold no such call: so this crate is below them, and one of SAFETY.md's tier 1. What slean makes of the
//! numbers is above it, in one place each: `slean_base::stack` calls [`stack`], [`has_room_for`] and [`address_space_left`],
//! `slean_base::concurrency` [`processors_online`] and [`Load`], and `slean_base::mem` the rest.
//!
//! Every function has an arm for Linux, macOS and Windows. On a system without one it does not compile.

pub mod descriptors;
pub mod fault;
pub mod files;
pub mod fork;
pub mod large_blocks;
pub mod late;
pub mod lend;
pub mod next;
pub mod objects;
#[cfg(target_os = "linux")]
pub mod older_c;
pub mod pages;
#[cfg(windows)]
pub mod places;
pub mod programs;
pub mod room;
pub mod shared;
pub mod start;
pub mod twice;
pub mod wake;

use core::time::Duration;

/// Has the C library write what its `stdout` holds, and nothing else: another stream may be one that a thread waits on.
pub fn flush_stdout() {
    // SAFETY: the C library's own stream, open for the life of the process.
    unsafe {
        #[cfg(unix)]
        let out = {
            unsafe extern "C" {
                #[cfg_attr(target_vendor = "apple", link_name = "__stdoutp")]
                static stdout: *mut libc::FILE;
            }
            stdout
        };
        #[cfg(windows)]
        let out = {
            unsafe extern "C" {
                fn __acrt_iob_func(index: u32) -> *mut libc::FILE;
            }
            __acrt_iob_func(1)
        };
        libc::fflush(out);
    }
}

/// The end of a process that can't go on: by the C library's `abort`, which asks before who's to be told of it ([`fault::before_the_end`]), on each system. (Rust's own asks nobody on Windows.)
pub fn abort() -> ! {
    // SAFETY: it takes nothing, and doesn't return.
    unsafe { libc::abort() }
}

/// The variables that a new program is to have, as Windows wants them: each `NAME=value` with a zero behind it, by the order of their names, and one zero more. (Its own functions look no further than to where a name
/// would be.)
#[cfg(windows)]
pub fn as_one_block(
    variables: impl IntoIterator<Item = (impl AsRef<std::ffi::OsStr>, impl AsRef<std::ffi::OsStr>)>,
) -> Vec<u16> {
    use std::os::windows::ffi::OsStrExt as _;
    let mut all: Vec<_> = variables.into_iter().collect();
    // (of two that are one to Windows, the first stays the first)
    all.sort_by(|(a, _), (b, _)| in_order(a.as_ref(), b.as_ref()));
    let mut block = Vec::new();
    for (name, value) in all {
        block.extend(name.as_ref().encode_wide().chain([u16::from(b'=')]));
        block.extend(value.as_ref().encode_wide().chain([0]));
    }
    let zeros = if block.is_empty() { 2 } else { 1 };
    block.extend(core::iter::repeat_n(0, zeros));
    block
}

/// The number by which a process is known to have ended that somebody else ended, whatever it was at: of a signal, or the exit code that Windows' own programs give it then.
pub const KILLED: i32 = if cfg!(windows) { 1 } else { 9 };

/// By which such number the process ended that ended with `status`; none for one that ended by itself. (On Windows both have an exit code, and one that's well is 0.)
pub fn ended_by(status: &std::process::ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    return std::os::unix::process::ExitStatusExt::signal(status);
    #[cfg(windows)]
    return status.code().filter(|code| *code != 0);
}

/// The calling thread sleeps from now on, for good, and no signal's handler runs on it any more. It takes no lock and no memory.
pub fn sleeps_for_good() -> ! {
    // SAFETY: the calling thread's own signal mask, from a set that's filled here.
    #[cfg(unix)]
    unsafe {
        let mut all: libc::sigset_t = core::mem::zeroed();
        libc::sigfillset(&mut all);
        libc::pthread_sigmask(libc::SIG_SETMASK, &all, core::ptr::null_mut());
    }
    loop {
        // SAFETY: waits for a signal, and none comes.
        #[cfg(unix)]
        unsafe {
            libc::pause()
        };
        // SAFETY: a number.
        #[cfg(windows)]
        unsafe {
            use windows_sys::Win32::System::Threading::{INFINITE, Sleep};
            Sleep(INFINITE)
        };
    }
}

/// Writes `text` to the process's standard error, for a thread that may take no lock: another one may have been stopped in the middle of a write by a stream.
pub fn says(text: &[u8]) {
    // SAFETY: the bytes of a slice.
    #[cfg(unix)]
    unsafe {
        libc::write(2, text.as_ptr().cast(), text.len())
    };
    // SAFETY: as above. (fits: a message of a few lines. It's nowhere where the process has no such stream.)
    #[cfg(windows)]
    unsafe {
        use windows_sys::Win32::Storage::FileSystem::WriteFile;
        use windows_sys::Win32::System::Console::{GetStdHandle, STD_ERROR_HANDLE};
        let (to, mut wrote) = (GetStdHandle(STD_ERROR_HANDLE), 0);
        let len = text.len() as u32;
        WriteFile(to, text.as_ptr(), len, &mut wrote, core::ptr::null_mut())
    };
}

/// Whether a process that ends by the C library's `abort` writes what its streams still hold: macOS' does, as POSIX has it, and the other two leave it.
pub const ABORT_WRITES_STREAMS: bool = cfg!(target_vendor = "apple");

/// Whether the system's own archiver, `ar`, reads from a file which files it's to take (`@list`): macOS' doesn't.
pub const AR_READS_A_LIST: bool = cfg!(not(target_vendor = "apple"));

/// How many bytes the arguments of a command can have, a zero and an address for each among them, whatever its variables are: a quarter of what the system lets both have together. (Windows: half of the letters that a line has.)
pub fn room_for_arguments() -> usize {
    // SAFETY: a question to the system.
    #[cfg(unix)]
    return usize::try_from(unsafe { libc::sysconf(libc::_SC_ARG_MAX) })
        .map_or(1 << 16, |room| room / 4);
    #[cfg(windows)]
    return 1 << 14;
}

/// Whether the environment has `name`, looked up where the C library keeps it: `slean_base::env` asks for a process
/// that has no memory to read it into.
pub fn has_variable(name: &core::ffi::CStr) -> bool {
    // SAFETY: a NUL-terminated name.
    !unsafe { libc::getenv(name.as_ptr()) }.is_null()
}

/// Whether `a` and `b` name the same variable of the environment: Windows has them without regard to capitals, by a table of its own.
pub fn is_one_variable(a: &std::ffi::OsStr, b: &std::ffi::OsStr) -> bool {
    #[cfg(unix)]
    return a == b;
    #[cfg(windows)]
    return in_order(a, b).is_eq();
}

/// How the names `a` and `b` stand to each other for Windows.
#[cfg(windows)]
fn in_order(a: &std::ffi::OsStr, b: &std::ffi::OsStr) -> core::cmp::Ordering {
    use std::os::windows::ffi::OsStrExt as _;
    use windows_sys::Win32::Globalization::{CSTR_EQUAL, CompareStringOrdinal};
    let [a, b] = [a, b].map(|name| Vec::from_iter(name.encode_wide()));
    let long = |name: &[u16]| i32::try_from(name.len()).ok();
    let (Some(of_a), Some(of_b)) = (long(&a), long(&b)) else {
        return a.cmp(&b);
    };
    // SAFETY: two texts with their lengths.
    unsafe { CompareStringOrdinal(a.as_ptr(), of_a, b.as_ptr(), of_b, 1).cmp(&CSTR_EQUAL) }
}

/// How many files [`allow_many_open_files`] lets a process have open at the most.
#[cfg(all(unix, not(target_vendor = "apple")))]
const MANY_FILES: libc::rlim_t = 65_536;
/// macOS says that there's no limit, and takes no larger one than this.
#[cfg(target_vendor = "apple")]
const MANY_FILES: libc::rlim_t = 10_240;

/// Lets this process have many files open, as far as the system lets it. What a login gives, 1,024 on Linux and 256 on macOS, is for programs that wait by `select`, which can't
/// count further; so is what the C library of Windows begins with, 512 streams. (Where it's higher already, it stays.) A program that this process starts would have the same limit from then on;
/// whoever starts one gives it the limit that this process was started with ([`start`]).
pub fn allow_many_open_files() {
    #[cfg(unix)]
    raise(start::was_allowed);
    #[cfg(windows)]
    {
        unsafe extern "C" {
            safe fn _setmaxstdio(streams: core::ffi::c_int) -> core::ffi::c_int;
        }
        _setmaxstdio(8192);
    }
}

/// Raises the limit, where that's higher than what this process has: `noted` is told of the one before while that still holds. Whether it's raised.
#[cfg(unix)]
fn raise(noted: impl FnOnce(libc::rlim_t)) -> bool {
    // SAFETY: a plain C struct that's filled in, and read.
    unsafe {
        let mut limit: libc::rlimit = core::mem::zeroed();
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) != 0 {
            return false;
        }
        let most = limit.rlim_max.min(MANY_FILES);
        if limit.rlim_cur >= most {
            return false;
        }
        noted(limit.rlim_cur);
        limit.rlim_cur = most;
        libc::setrlimit(libc::RLIMIT_NOFILE, &limit) == 0
    }
}

/// From now on a crash of this process, or of a program that it starts, leaves nothing behind: no core file, which has all of its memory, and on Windows no report and no window that asks somebody.
pub fn leaves_nothing_when_it_crashes() {
    #[cfg(unix)]
    // SAFETY: a limit of this process's own, from a plain C struct.
    unsafe {
        // (1, not 0: Linux gives the memory to a program that takes core files, `core_pattern` with a `|`, at a limit of 0 as well)
        let one = libc::rlimit {
            rlim_cur: 1,
            rlim_max: 1,
        };
        libc::setrlimit(libc::RLIMIT_CORE, &one);
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::Diagnostics::Debug as debug;
        // SAFETY: a setting of the process, a number.
        unsafe { debug::SetErrorMode(debug::GetErrorMode() | debug::SEM_NOGPFAULTERRORBOX) };
    }
}

/// `f`, while this process may have many files open, and then it has the limit from before: for what's made once, while there's one thread, as large as [`allow_many_open_files`] will need it.
pub fn while_many_may_be_open(f: impl FnOnce()) {
    #[cfg(unix)]
    {
        let mut few = 0;
        let is_raised = raise(|was| few = was);
        f();
        if is_raised {
            start::set_limit(few);
        }
    }
    #[cfg(windows)]
    f();
}

/// The calling thread's stack: its lowest address, and its size in bytes. `None` where the system fails to say (glibc
/// reads a file for a process's first thread, and allocates).
pub fn stack() -> Option<(usize, usize)> {
    #[cfg(all(unix, not(target_vendor = "apple")))]
    // SAFETY: the calling thread's own attributes, into locals: `pthread_getattr_np` initializes `attr`, which is
    // destroyed once.
    unsafe {
        let mut attr: libc::pthread_attr_t = core::mem::zeroed();
        if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) != 0 {
            return None;
        }
        let (mut low, mut size) = (core::ptr::null_mut(), 0);
        let got = libc::pthread_attr_getstack(&attr, &mut low, &mut size) == 0;
        libc::pthread_attr_destroy(&mut attr);
        got.then_some((low.addr(), size))
    }
    #[cfg(target_vendor = "apple")]
    // SAFETY: queries of the calling thread. Darwin's pthreads give the stack's top (Lean's stackinfo.cpp).
    unsafe {
        let me = libc::pthread_self();
        let size = libc::pthread_get_stacksize_np(me);
        let top = libc::pthread_get_stackaddr_np(me).addr();
        Some((top.checked_sub(size)?, size))
    }
    #[cfg(windows)]
    // SAFETY: two locals, written by the call.
    unsafe {
        let (mut low, mut high) = (0, 0);
        windows_sys::Win32::System::Threading::GetCurrentThreadStackLimits(&mut low, &mut high);
        (low != 0).then_some((low, high.saturating_sub(low)))
    }
}

/// The calling thread's stack pointer: the frames of whoever calls this lie above it. (But for a function that calls nobody, which may use 128 bytes below it on x86-64 and on
/// Apple's ARM: whoever gives back what's below leaves more than that. A local variable's address needn't be near it at all: AddressSanitizer keeps those on
/// a stack of its own in the heap.)
#[inline(always)]
pub fn stack_pointer() -> usize {
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    {
        let at: usize;
        // SAFETY: each reads one register, and nothing else.
        unsafe {
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!("mov {}, rsp", out(reg) at, options(nomem, nostack, preserves_flags));
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!("mov {}, sp", out(reg) at, options(nomem, nostack, preserves_flags));
        }
        at
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        let here = 0u8;
        core::hint::black_box(&raw const here).addr()
    }
}

/// The part of the calling thread's stack that lies more than `most` bytes below here, in whole pages. None where the thread runs on another one: an evaluation's
/// second one, a coroutine's. ([`stack`]'s lowest address is above the guard for threads that std
/// starts, by glibc's and musl's answer and Darwin's; one page more is left as it is all the same.)
#[cfg(unix)]
fn rest_of_stack(most: usize) -> Option<(usize, usize)> {
    let here = stack_pointer();
    // SAFETY: `sysconf` has no preconditions.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    let (low, size) = stack()?;
    if !(low..low + size).contains(&here) {
        return None;
    }
    let from = (low + page).next_multiple_of(page);
    // (the frames that the next calls need are above it)
    let to = here.checked_sub(most.max(64 << 10))? / page * page;
    (from < to).then_some((from, to))
}

/// Gives back the memory that the calling thread's stack has from `low`, its lowest address, up to `end`. The thread may come there again, and has new memory then. For a signal's handler, too.
///
/// # Safety
/// Whole pages of the calling thread's own stack. Nobody reads what's there any more, and the frames that are in use, those of the next calls among them, are above it.
pub unsafe fn give_back_stack(low: usize, end: usize) {
    // SAFETY: the caller's contract.
    unsafe {
        #[cfg(unix)]
        pages::anew(low, end - low);
        #[cfg(windows)]
        windows_stack::gives_back(low, end);
    }
}

/// The calling thread goes on at `top` of its own stack, with `f`, and never comes back to where it was: nobody needs what's below `top`, nor the stack that a signal's handler runs on, if it was on that.
///
/// # Safety
/// `top` lies in the calling thread's own stack, where that has memory or gets it by itself; what's below it nobody reads any more; and nothing that lies between here and the thread's first frame has to be dropped.
pub unsafe fn goes_on_at(top: usize, f: extern "C" fn() -> !) -> ! {
    // (as a call finds it: on a multiple of 16, with the 32 bytes above it that belong to who's called on Windows)
    let top = (top & !15) - 64;
    // SAFETY: the caller's contract; `f` never returns.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!("mov rsp, {}", "xor ebp, ebp", "call {}", "ud2", in(reg) top, in(reg) f, options(noreturn));
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!("mov sp, {}", "mov x29, xzr", "blr {}", "brk #1", in(reg) top, in(reg) f, options(noreturn));
    }
}

/// The calling thread's stack ends `most` bytes below here from now on, until [`whole_stack`]: what's below isn't there, takes no memory, and whoever gets there
/// has run over the stack. The lowest address that's left; none where the system can't do that, or where there isn't more anyway.
pub fn end_stack_below(most: usize) -> Option<usize> {
    #[cfg(unix)]
    {
        let (from, to) = rest_of_stack(most)?;
        // SAFETY: whole pages of the calling thread's own stack, below every frame that's in use: nobody else has anything there, and what earlier calls left there
        // nobody reads.
        let is_gone = unsafe {
            pages::anew(from, to - from);
            libc::mprotect(from as *mut _, to - from, libc::PROT_NONE) == 0
        };
        is_gone.then_some(to)
    }
    #[cfg(windows)]
    windows_stack::ends(most)
}

/// All of the calling thread's stack is there again ([`end_stack_below`]). Whether it is: under a limit on a process's data (`ulimit -d`) the system may refuse that. (To be
/// called on that stack: from another one it changes nothing, and says yes.)
pub fn whole_stack() -> bool {
    #[cfg(unix)]
    if let Some((from, to)) = rest_of_stack(0) {
        // SAFETY: as above: pages of the thread's own stack that no frame is on, to be read and written as all of it.
        return unsafe {
            libc::mprotect(
                from as *mut _,
                to - from,
                libc::PROT_READ | libc::PROT_WRITE,
            )
        } == 0;
    }
    #[cfg(windows)]
    windows_stack::is_whole();
    true
}

/// Windows has a record of each thread's stack, and goes by that as the stack grows, as it runs over and as the thread ends. So a stack ends where that says so ([`end_stack_below`]).
#[cfg(windows)]
mod windows_stack {
    use core::cell::Cell;
    use core::ffi::c_void;
    use windows_sys::Win32::System::Memory::{
        MEM_DECOMMIT, PAGE_GUARD, PAGE_READWRITE, VirtualFree, VirtualProtect,
    };
    use windows_sys::Win32::System::Threading::IsThreadAFiber;

    /// Where the calling thread's record says from where on its stack has memory (`NT_TIB::StackLimit`). The page below that tells the system once somebody comes there, which gives
    /// memory for the next one then.
    const HAS_FROM: usize = 0x10;
    /// And where it says how far down that may go, the lowest address of what was set aside for the stack (`TEB::DeallocationStack`, which `GetCurrentThreadStackLimits` gives).
    const ENDS_AT: usize = 0x1478;
    /// How many pages above its end a stack counts as one that hasn't come there yet: more than the system leaves free at the end ([`super::stack_ends_early`]).
    const ABOVE: usize = 32;

    std::thread_local! {
        /// What the record said for [`ENDS_AT`] while the stack ends earlier: else 0.
        static WAS: Cell<usize> = const { Cell::new(0) };
    }

    /// What the calling thread's record says at `place`.
    fn read(place: usize) -> usize {
        let says;
        // SAFETY: a pointer in the thread's own record, at one of the two places above.
        unsafe {
            core::arch::asm!("mov {}, gs:[{}]", out(reg) says, in(reg) place, options(nostack, readonly, preserves_flags));
        }
        says
    }

    /// # Safety
    /// It's so, for a system that goes by it from then on.
    unsafe fn write(place: usize, says: usize) {
        // SAFETY: as above, and the caller's word.
        unsafe {
            core::arch::asm!("mov gs:[{}], {}", in(reg) place, in(reg) says, options(nostack, preserves_flags));
        }
    }

    /// Whether the thread may be on another stack than its own, a fiber's, for which it has another record.
    fn is_a_fiber() -> bool {
        // SAFETY: no preconditions.
        unsafe { IsThreadAFiber() != 0 }
    }

    /// The calling thread's stack is as one that has grown down to `from` and no further: the page below that tells the system, those below that one have no memory, and the record says so. (Where it hasn't grown that far it stays as it is.) Whether
    /// that's so.
    ///
    /// # Safety
    /// `low` is the stack's lowest address and `from` a page's in it, more than two above that; nobody reads what's below any more, and the frames that are in use, those of the next calls among them, are above it.
    unsafe fn has_grown_to(from: usize, low: usize) -> bool {
        if read(HAS_FROM) >= from {
            return true;
        }
        let page = super::page_size();
        let tells = from - page;
        let (how, mut was) = (PAGE_READWRITE | PAGE_GUARD, 0);
        // SAFETY: whole pages of the calling thread's own stack (the caller's word), and what the system goes by from then on.
        unsafe {
            if VirtualProtect(tells as *const c_void, page, how, &mut was) == 0 {
                return false;
            }
            write(HAS_FROM, from);
            VirtualFree(low as *mut c_void, tells - low, MEM_DECOMMIT);
        }
        true
    }

    /// [`super::give_back_stack`]. (A fiber's stack, too: its record is the thread's while it runs.)
    ///
    /// # Safety
    /// As there.
    pub unsafe fn gives_back(low: usize, end: usize) {
        if end - low > 2 * super::page_size() {
            // SAFETY: the caller's contract.
            unsafe { has_grown_to(end, low) };
        }
    }

    /// [`super::end_stack_below`].
    pub fn ends(most: usize) -> Option<usize> {
        if is_a_fiber() {
            return None;
        }
        let page = super::page_size();
        let low = match WAS.get() {
            0 => super::stack()?.0,
            was => was,
        };
        // (the frames that the next calls need are above those pages)
        let to = super::stack_pointer().checked_sub(most.max(2 * ABOVE * page))? / page * page;
        if to <= low {
            return None;
        }
        // SAFETY: whole pages of the calling thread's own stack, below every frame that's in use: nobody else has anything there, and what earlier calls left there nobody reads.
        unsafe {
            if !has_grown_to(to + ABOVE * page, low) {
                return None;
            }
            write(ENDS_AT, to);
        }
        WAS.set(low);
        Some(to)
    }

    /// [`super::whole_stack`].
    pub fn is_whole() {
        if WAS.get() != 0 && !is_a_fiber() {
            // SAFETY: what the system wrote there itself.
            unsafe { write(ENDS_AT, WAS.replace(0)) };
        }
    }
}

/// Whether the process gets `size` more bytes for the stack of a thread now. Nothing of it is used: what refuses it is
/// a limit on the address space, or a system that promises no more memory than it has (so it is asked for as a
/// stack is, to be written).
pub fn has_room_for(size: usize) -> bool {
    // (Windows gives a stack addresses alone, and memory page by page)
    let its = match cfg!(windows) {
        true => pages::reserve(size),
        false => pages::new(size),
    };
    // SAFETY: what was just given, and nobody has it.
    its.inspect(|&at| unsafe { pages::free(at, size) })
        .is_some()
}

/// How much more address space this process may take, where that has a limit (`ulimit -v`). `None` where it has none, or the
/// system doesn't say.
pub fn address_space_left() -> Option<usize> {
    #[cfg(target_os = "linux")]
    {
        // SAFETY: `getrlimit` fills in the plain C struct that it's given.
        let limit = unsafe {
            let mut limit: libc::rlimit = core::mem::zeroed();
            (libc::getrlimit(libc::RLIMIT_AS, &mut limit) == 0).then_some(limit.rlim_cur)?
        };
        if limit == libc::RLIM_INFINITY {
            return None;
        }
        let statm = std::fs::read_to_string("/proc/self/statm").ok()?;
        let pages: usize = statm.split_whitespace().next()?.parse().ok()?;
        let taken = pages.checked_mul(page_size())?;
        Some(usize::try_from(limit).ok()?.saturating_sub(taken))
    }
    #[cfg(not(target_os = "linux"))]
    None
}

/// The machine's processors that are online, whichever of them this process may use. `None` where the system fails to
/// say.
pub fn processors_online() -> Option<usize> {
    #[cfg(unix)]
    // SAFETY: `sysconf` has no preconditions.
    let n = unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) };
    #[cfg(windows)]
    // SAFETY: `SYSTEM_INFO` is a plain C struct, which `GetSystemInfo` fills in.
    let n = unsafe {
        use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
        let mut info: SYSTEM_INFO = core::mem::zeroed();
        GetSystemInfo(&mut info);
        info.dwNumberOfProcessors
    };
    usize::try_from(n).ok().filter(|&n| n > 0)
}

/// How many of the machine's processors have nothing to do, for somebody who begins more where one hasn't.
///
/// Linux counts the threads that run or wait for a processor. macOS and Windows count for how long the processors had nothing to do: so there an answer is about the time since it was asked last,
/// or since this was made. (After a long time the first one says little of now, and the next one, some milliseconds later, says it.)
#[derive(Debug)]
pub struct Load {
    /// What [`spent`] said then, and that answer.
    #[cfg(not(target_os = "linux"))]
    last: Option<(Spent, usize)>,
}

impl Load {
    /// For how long an answer is gone by. Linux' is some system calls away, more on a busy machine than a short piece of work takes. The others count by 10 ms (macOS) or 16 (Windows), and know
    /// nothing of a shorter time.
    pub const HOLDS: Duration = Duration::from_millis(match cfg!(target_os = "linux") {
        true => 3,
        false => 20,
    });

    pub fn new() -> Load {
        Load {
            #[cfg(not(target_os = "linux"))]
            last: spent().map(|now| (now, 0)),
        }
    }

    /// How many of `processors`, those that this process may use, have nothing to do. `None` where the system fails to say.
    pub fn idle(&mut self, processors: usize) -> Option<usize> {
        #[cfg(target_os = "linux")]
        {
            // (the fourth field, `3/1024`: those threads, and all that there are)
            let load = std::fs::read_to_string("/proc/loadavg").ok()?;
            let at_work = load.split_whitespace().nth(3)?.split('/').next()?;
            Some(processors.saturating_sub(at_work.parse().ok()?))
        }
        #[cfg(not(target_os = "linux"))]
        {
            let now = spent()?;
            // (where nothing is known of the time since then, the last answer is the better one)
            let idle = self.last.map_or(0, |(then, idle)| {
                now.idle_since(then, processors).unwrap_or(idle)
            });
            self.last = Some((now, idle));
            Some(idle)
        }
    }
}

impl Default for Load {
    fn default() -> Self {
        Self::new()
    }
}

/// For how long the machine's processors have had nothing to do so far, and for how long they were there, all together, in steps of 10 ms. (Past the highest number they begin at 0 again.)
#[cfg(any(not(target_os = "linux"), test))]
#[derive(Clone, Copy, Debug)]
struct Spent {
    idle: u32,
    all: u32,
}

#[cfg(any(not(target_os = "linux"), test))]
impl Spent {
    /// How many of `processors` had nothing to do since `then`, on average, to the nearest number. `None` where so little time has gone by that nobody knows.
    fn idle_since(self, then: Spent, processors: usize) -> Option<usize> {
        let [idle, all] = [(self.idle, then.idle), (self.all, then.all)];
        let [idle, all] = [idle, all].map(|(now, then)| u64::from(now.wrapping_sub(then)));
        // fits: no more than `processors`
        let of = |all| ((processors as u64 * idle.min(all) + all / 2) / all) as usize;
        (all > 0).then(|| of(all))
    }
}

/// What each processor of a Mac has done so far, in steps of 10 ms: work for programs, the system's own, nothing, and work for programs that let others go first (`CPU_STATE_USER` and those
/// after it).
#[cfg(target_vendor = "apple")]
#[allow(
    deprecated,
    reason = "libc's own binding, which names another crate for more of them"
)]
pub fn each_processor() -> Option<Vec<[u32; 4]>> {
    let (mut processors, mut words) = (0, 0);
    let mut info: libc::processor_info_array_t = core::ptr::null_mut();
    // SAFETY: the system makes a list with a plain C struct for each processor, `words` long, which is read and then given back.
    unsafe {
        let (host, flavor) = (libc::mach_host_self(), libc::PROCESSOR_CPU_LOAD_INFO);
        let got = libc::host_processor_info(host, flavor, &mut processors, &mut info, &mut words);
        if got != libc::KERN_SUCCESS {
            return None;
        }
        let each: *const libc::processor_cpu_load_info = info.cast_const().cast();
        let each = core::slice::from_raw_parts(each, processors as usize);
        let each = each.iter().map(|p| p.cpu_ticks).collect();
        let size = words as usize * size_of::<libc::integer_t>();
        libc::vm_deallocate(libc::mach_task_self(), info.addr(), size);
        Some(each)
    }
}

#[cfg(target_vendor = "apple")]
fn spent() -> Option<Spent> {
    let each = each_processor()?;
    let sum = |of: &mut dyn Iterator<Item = u32>| of.fold(0, u32::wrapping_add);
    Some(Spent {
        idle: sum(&mut each.iter().map(|p| p[libc::CPU_STATE_IDLE as usize])),
        all: sum(&mut each.iter().flatten().copied()),
    })
}

#[cfg(windows)]
fn spent() -> Option<Spent> {
    use windows_sys::Win32::Foundation::FILETIME;
    use windows_sys::Win32::System::Threading::GetSystemTimes;
    let mut times = [FILETIME::default(); 3];
    let [idle, kernel, user] = &mut times;
    // SAFETY: three plain C structs, which the system fills in.
    let got = unsafe { GetSystemTimes(idle, kernel, user) };
    // (in steps of 100 ns. The kernel's time has the one in which a processor had nothing to do)
    let of = |t: FILETIME| u64::from(t.dwHighDateTime) << 32 | u64::from(t.dwLowDateTime);
    let [idle, kernel, user] = times.map(of);
    (got != 0).then(|| Spent {
        idle: (idle / 100_000) as u32,
        all: (kernel.wrapping_add(user) / 100_000) as u32,
    })
}

/// The machine's memory, in bytes.
#[derive(Clone, Copy, Debug)]
pub struct Memory {
    pub total: u64,
    /// What programs can still have before the system swaps or compresses what others hold: what is free, and what only
    /// copies files.
    pub available: u64,
    /// What libuv calls free: [`Memory::available`], but on macOS without the copies of files.
    pub free: u64,
}

/// The machine's memory now. (0 is what a system says that fails to answer: no room.)
pub fn memory() -> Memory {
    #[cfg(target_os = "linux")]
    {
        let text = std::fs::read_to_string("/proc/meminfo").unwrap_or_default();
        let field = |name| kib(&text, name).filter(|&n| n > 0);
        let without = || {
            // SAFETY: a plain C struct, which `sysinfo` fills in.
            unsafe {
                let mut info: libc::sysinfo = core::mem::zeroed();
                libc::sysinfo(&mut info);
                let unit = u64::from(info.mem_unit);
                (info.totalram * unit, info.freeram * unit)
            }
        };
        let total = field("MemTotal").unwrap_or_else(|| without().0);
        let available = field("MemAvailable").unwrap_or_else(|| without().1);
        Memory {
            total,
            available,
            free: available,
        }
    }
    #[cfg(target_os = "macos")]
    {
        let number = |name: &core::ffi::CStr| {
            let (mut n, mut size) = (0u64, size_of::<u64>());
            // SAFETY: at most the 8 bytes of `n` are written (a 32-bit number fills its low half).
            unsafe {
                let at = (&raw mut n).cast();
                libc::sysctlbyname(name.as_ptr(), at, &mut size, core::ptr::null_mut(), 0);
            }
            n
        };
        // SAFETY: a plain C struct, of which the system fills in as much as it knows.
        let pages = unsafe {
            let mut pages: libc::vm_statistics64 = core::mem::zeroed();
            let mut words = libc::HOST_VM_INFO64_COUNT;
            #[allow(
                deprecated,
                reason = "libc's own binding, which names another crate for more of them"
            )]
            let host = libc::mach_host_self();
            libc::host_statistics64(
                host,
                libc::HOST_VM_INFO64,
                (&raw mut pages).cast(),
                &mut words,
            );
            pages
        };
        let page = number(c"hw.pagesize");
        // (as the Activity Monitor counts what is used: programs' own memory that can't be thrown away, the system's,
        // and what is compressed)
        let used = u64::from(pages.internal_page_count)
            .saturating_sub(pages.purgeable_count.into())
            + u64::from(pages.wire_count)
            + u64::from(pages.compressor_page_count);
        let total = number(c"hw.memsize");
        Memory {
            total,
            available: total.saturating_sub(used * page),
            free: u64::from(pages.free_count) * page,
        }
    }
    #[cfg(windows)]
    // SAFETY: a plain C struct that says its size, which the system fills in.
    unsafe {
        use windows_sys::Win32::System::SystemInformation::{GlobalMemoryStatusEx, MEMORYSTATUSEX};
        let mut status: MEMORYSTATUSEX = core::mem::zeroed();
        // fits: a struct's size
        status.dwLength = size_of::<MEMORYSTATUSEX>() as u32;
        GlobalMemoryStatusEx(&mut status);
        let available = status.ullAvailPhys;
        Memory {
            total: status.ullTotalPhys,
            available,
            free: available,
        }
    }
}

/// The memory that a process holds, in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
    /// What is in the machine's memory now, with the files that it maps, and the most that ever was.
    pub resident: u64,
    pub most: u64,
    /// The process's own, no copy of a file: in memory, compressed or swapped out.
    pub own: u64,
}

/// What the process `pid` holds, this one where `None`. `None` when there is no such process that this one may ask about.
pub fn held(pid: Option<u32>) -> Option<Held> {
    #[cfg(target_os = "linux")]
    {
        let of = pid.map_or_else(|| "self".to_owned(), |pid| pid.to_string());
        held_as_status_says(&std::fs::read_to_string(format!("/proc/{of}/status")).ok()?)
    }
    #[cfg(target_os = "macos")]
    // SAFETY: a plain C struct of the version asked for, which the system fills in.
    unsafe {
        let pid = pid.unwrap_or_else(std::process::id);
        let mut info: libc::rusage_info_v4 = core::mem::zeroed();
        let at = (&raw mut info).cast();
        if libc::proc_pid_rusage(i32::try_from(pid).ok()?, libc::RUSAGE_INFO_V4, at) != 0 {
            return None;
        }
        Some(Held {
            resident: info.ri_resident_size,
            most: info
                .ri_lifetime_max_phys_footprint
                .max(info.ri_resident_size),
            own: info.ri_phys_footprint,
        })
    }
    #[cfg(windows)]
    // SAFETY: a handle of its own, closed again (this process's needs no closing), and a plain C struct that says its
    // size, which the system fills in.
    unsafe {
        use windows_sys::Win32::Foundation::CloseHandle;
        use windows_sys::Win32::System::ProcessStatus::{
            K32GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS_EX,
        };
        use windows_sys::Win32::System::Threading::{
            GetCurrentProcess, OpenProcess, PROCESS_QUERY_LIMITED_INFORMATION,
        };
        let process = match pid {
            Some(pid) => OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid),
            None => GetCurrentProcess(),
        };
        if process.is_null() {
            return None;
        }
        let mut info: PROCESS_MEMORY_COUNTERS_EX = core::mem::zeroed();
        // fits: a struct's size
        info.cb = size_of::<PROCESS_MEMORY_COUNTERS_EX>() as u32;
        let size = info.cb;
        let got = K32GetProcessMemoryInfo(process, (&raw mut info).cast(), size) != 0;
        if pid.is_some() {
            CloseHandle(process);
        }
        got.then(|| Held {
            resident: info.WorkingSetSize as u64,
            most: info.PeakWorkingSetSize as u64,
            own: info.PrivateUsage as u64,
        })
    }
}

/// [`held`] as a `/proc/<pid>/status` has it. Pages that are swapped out are still the process's: a budget that left them
/// out let a Lake process whose cold pages the system had swapped out go on past twice its budget. (A sandbox's `/proc`
/// may not tell the pages of files apart: then all are its own.)
#[cfg(target_os = "linux")]
fn held_as_status_says(status: &str) -> Option<Held> {
    let field = |name| kib(status, name);
    let resident = field("VmRSS")?;
    Some(Held {
        resident,
        most: field("VmHWM").unwrap_or(resident),
        // (memory of its own that has a descriptor is told apart: spec 017 FR83)
        own: field("RssAnon").unwrap_or(resident)
            + field("RssShmem").unwrap_or(0)
            + field("VmSwap").unwrap_or(0),
    })
}

/// The bytes of the field `name` in a text of `<name>: <n> kB` lines.
#[cfg(target_os = "linux")]
fn kib(text: &str, name: &str) -> Option<u64> {
    let line = text
        .lines()
        .find_map(|l| l.strip_prefix(name)?.strip_prefix(':'))?;
    let kib: u64 = line.split_whitespace().next()?.parse().ok()?;
    kib.checked_mul(1024)
}

/// How many threads this process has, and how many mappings the system allows it to have (`vm.max_map_count`). `None` on a
/// system without such a limit, or one that doesn't say.
pub fn threads_and_most_mappings() -> Option<(usize, usize)> {
    #[cfg(target_os = "linux")]
    {
        let most = std::fs::read_to_string("/proc/sys/vm/max_map_count").ok()?;
        let status = std::fs::read_to_string("/proc/self/status").ok()?;
        let threads = status.lines().find_map(|l| l.strip_prefix("Threads:"))?;
        Some((threads.trim().parse().ok()?, most.trim().parse().ok()?))
    }
    #[cfg(not(target_os = "linux"))]
    None
}

/// How many mappings of memory and files this process has. `None` where the system doesn't say.
pub fn mappings() -> Option<usize> {
    #[cfg(target_os = "linux")]
    {
        use std::io::Read;
        let mut maps = std::fs::File::open("/proc/self/maps").ok()?;
        let (mut some, mut lines) = ([0; 4096], 0);
        loop {
            match maps.read(&mut some).ok()? {
                0 => return Some(lines),
                n => lines += some[..n].iter().filter(|&&b| b == b'\n').count(),
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    None
}

/// Room for a signal handler where the calling thread's own stack has run over: a signal stack of 64 KB on Unix, where the
/// handler says so, and what Windows leaves free for that at the end of the stack. It's the thread's until this is dropped.
pub struct SignalStack {
    #[cfg(unix)]
    stack: *mut core::ffi::c_void,
}

impl SignalStack {
    #[cfg(unix)]
    pub fn new() -> SignalStack {
        // SAFETY: `sigaltstack` gets a block of `size` bytes from `malloc` for the calling thread;
        // the block lives until `drop` disables the signal stack, then frees it.
        unsafe {
            let size = libc::SIGSTKSZ.max(64 * 1024);
            let stack = libc::malloc(size);
            if !stack.is_null() {
                let ss = libc::stack_t {
                    ss_sp: stack,
                    ss_size: size,
                    ss_flags: 0,
                };
                libc::sigaltstack(&ss, core::ptr::null_mut());
            }
            SignalStack { stack }
        }
    }

    #[cfg(windows)]
    pub fn new() -> SignalStack {
        stack_ends_early(64 * 1024);
        SignalStack {}
    }
}

impl Default for SignalStack {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(unix)]
impl Drop for SignalStack {
    fn drop(&mut self) {
        if self.stack.is_null() {
            return;
        }
        // SAFETY: the thread's signal stack is disabled before the block `new` gave
        // `sigaltstack` (and nothing else) is freed.
        unsafe {
            let ss = libc::stack_t {
                ss_sp: core::ptr::null_mut(),
                ss_size: 0,
                ss_flags: libc::SS_DISABLE,
            };
            libc::sigaltstack(&ss, core::ptr::null_mut());
            libc::free(self.stack);
        }
    }
}

/// How many bytes at the end of the calling thread's stack the system keeps for whoever handles that it has run over ([`stack_ends_early`]). None for a thread that nobody has asked that for, as one that C code
/// has started. For a handler, too: it's read in the thread's own record.
#[cfg(windows)]
pub fn kept_at_the_stacks_end() -> usize {
    use windows_sys::Win32::System::Threading::SetThreadStackGuarantee;
    // (0 changes nothing, and is answered with what there is)
    let mut kept = 0;
    // SAFETY: a number of this function's.
    match unsafe { SetThreadStackGuarantee(&mut kept) } {
        0 => 0,
        _ => kept as usize,
    }
}

/// The system says that the stack that the calling thread runs on, its own or a fiber's, has run over (`EXCEPTION_STACK_OVERFLOW`) where at least `size` bytes of it are left, and the
/// thread has these from then on. It's said once. Whether the system does that. (Less than what was asked for before changes nothing.)
#[cfg(windows)]
pub fn stack_ends_early(size: u32) -> bool {
    use windows_sys::Win32::System::Memory::{PAGE_GUARD, PAGE_READWRITE, VirtualProtect};
    use windows_sys::Win32::System::Threading::SetThreadStackGuarantee;
    let mut left = size;
    // SAFETY: a number of this function's.
    if unsafe { SetThreadStackGuarantee(&mut left) } == 0 {
        return false;
    }
    // (Windows lets a stack grow by a page that says when somebody comes to it, and has no memory below that yet: then this is refused. wine has all of the stack from the start, with that page at its
    // end, and goes by what it's asked for only where a thread comes to such a page. So there has to be one here.)
    let page = page_size();
    if let Some((low, _)) = stack()
        && let Some(room) = stack_pointer().checked_sub(low + size as usize)
        && room > 16 * page
    {
        let mut was = 0;
        let last = (low + size as usize) / page * page;
        // SAFETY: a page of the calling thread's stack, far below each frame.
        unsafe {
            VirtualProtect(
                last as *const _,
                page,
                PAGE_READWRITE | PAGE_GUARD,
                &mut was,
            );
        }
    }
    true
}

/// Makes the `len` bytes from `at` on read-only. Whether the system did: it refuses where the process has as many mappings
/// as it may.
///
/// # Safety
/// Whole pages of the caller's own private memory, into which nothing writes any more.
pub unsafe fn read_only(at: *mut u8, len: usize) -> bool {
    #[cfg(unix)]
    // SAFETY: the caller's contract.
    unsafe {
        libc::mprotect(at.cast(), len, libc::PROT_READ) == 0
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::Memory::{PAGE_READONLY, VirtualProtect};
        let mut was = 0;
        // SAFETY: the caller's contract.
        unsafe { VirtualProtect(at.cast(), len, PAGE_READONLY, &mut was) != 0 }
    }
}

/// Makes the `len` bytes from `at` on writable again, which [`read_only`] or the system's loader had made read-only. Whether the system
/// did.
///
/// # Safety
/// Whole pages of private memory, whose owner lets the caller write there.
#[cfg(target_os = "linux")]
pub(crate) unsafe fn writable(at: *mut u8, len: usize) -> bool {
    // SAFETY: the caller's contract.
    unsafe { libc::mprotect(at.cast(), len, libc::PROT_READ | libc::PROT_WRITE) == 0 }
}

/// Has the processor fetch what lies at `at` into its cache, to be written soon. It reads nothing and never faults, whatever the address: nobody sees
/// a difference but in time.
#[inline(always)]
pub fn fetch_to_write<T>(at: *const T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: a hint for the processor.
    unsafe {
        use core::arch::x86_64::{_MM_HINT_ET0, _mm_prefetch};
        _mm_prefetch::<_MM_HINT_ET0>(at.cast());
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: as above.
    unsafe {
        core::arch::asm!("prfm pstl1keep, [{}]", in(reg) at, options(nostack, preserves_flags));
    }
}

/// Whether what a program inherits of the process that starts it is a matter of the whole process, whichever thread starts it: on Windows, where a handle can be inherited by
/// anybody or by nobody, and on macOS, where a pipe or a socket is made first and marked afterwards. Linux makes one that nobody inherits in one call.
pub const INHERITS_FROM_ALL_THREADS: bool = cfg!(not(target_os = "linux"));

/// Gives the memory of `len` bytes at `at` back to the system, until they're asked for again ([`take_back`]); the addresses stay this process's. Nobody may go by it that zeros are there then.
///
/// - Linux (`MADV_DONTNEED`): zeros are there from then on, for whoever touches them, but where somebody has locked the memory (`mlock`): that stays as it is. An emulator may leave all of it so, and say that it's done (QEMU before 8).
/// - macOS (`MADV_FREE_REUSABLE`): the kernel takes the pages when it needs memory, and what they held may stay until then. They no longer count as the process's from now on;
///   after `MADV_FREE` they'd do so until the kernel has taken them.
/// - Windows (`MEM_DECOMMIT`): the system no longer promises the memory either, and nobody may touch it. Zeros are there once it's asked for again.
///
/// # Safety
/// Whole pages of memory that this process has got for itself, no file's, whose bytes nobody reads or writes until they're asked for again.
pub unsafe fn give_back(at: usize, len: usize) {
    #[cfg(target_os = "linux")]
    const NOT_NEEDED: libc::c_int = libc::MADV_DONTNEED;
    #[cfg(target_os = "macos")]
    const NOT_NEEDED: libc::c_int = libc::MADV_FREE_REUSABLE;
    // SAFETY: the caller's contract.
    unsafe {
        #[cfg(unix)]
        libc::madvise(at as *mut _, len, NOT_NEEDED);
        #[cfg(windows)]
        {
            use windows_sys::Win32::System::Memory::{MEM_DECOMMIT, VirtualFree};
            VirtualFree(at as *mut _, len, MEM_DECOMMIT);
        }
    }
}

/// Asks for the memory of `len` bytes at `at` again, before anybody touches it: what [`give_back`] took of it. Whether it's there; the system's error says why not, on Windows,
/// where all of the memory may be promised by now.
///
/// # Safety
/// Whole pages of memory that this process has got for itself, no file's.
pub unsafe fn take_back(at: usize, len: usize) -> bool {
    #[cfg(target_os = "linux")]
    let _ = (at, len);
    #[cfg(target_os = "macos")]
    // SAFETY: the caller's contract. It says of the pages that they count again.
    unsafe {
        libc::madvise(at as *mut _, len, libc::MADV_FREE_REUSE)
    };
    #[cfg(windows)]
    // SAFETY: the caller's contract. Pages that are there stay as they are.
    unsafe {
        use windows_sys::Win32::System::Memory::{MEM_COMMIT, PAGE_READWRITE, VirtualAlloc};
        if VirtualAlloc(at as *const _, len, MEM_COMMIT, PAGE_READWRITE).is_null() {
            return false;
        }
    }
    true
}

/// The word at `at`, which another thread may be writing at this moment: what was there before that, or what it writes. (An instruction's read: to the compiler's rules one of two
/// threads that read and write one place at a time has to say so, and the other one can be anybody's code.)
///
/// # Safety
/// Aligned memory that's there.
#[inline(always)]
pub unsafe fn word_at(at: usize) -> usize {
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    {
        let word: usize;
        // SAFETY: the caller's contract; each reads one word, and nothing else.
        unsafe {
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!("mov {}, qword ptr [{}]", out(reg) word, in(reg) at, options(nostack, readonly, preserves_flags));
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!("ldr {}, [{}]", out(reg) word, in(reg) at, options(nostack, readonly, preserves_flags));
        }
        word
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    // SAFETY: the caller's contract.
    unsafe {
        (at as *const usize).read_volatile()
    }
}

/// Copies `to.len()` words from `at`, memory that another thread may write to or [`give_back`] meanwhile. Whether all of it was there: on Linux and macOS what was given back can be read.
///
/// # Safety
/// Aligned memory that this process has got for itself, there or given back.
pub unsafe fn copies_if_there(at: usize, to: &mut [u64]) -> bool {
    #[cfg(unix)]
    for (i, word) in to.iter_mut().enumerate() {
        // SAFETY: the caller's contract.
        *word = unsafe { (at as *const u64).add(i).read_volatile() };
    }
    #[cfg(windows)]
    // SAFETY: the system writes that many bytes, and fails where it can't read one of them.
    unsafe {
        use windows_sys::Win32::System::Diagnostics::Debug::ReadProcessMemory;
        use windows_sys::Win32::System::Threading::GetCurrentProcess;
        let (from, len) = (at as *const _, size_of_val(to));
        let copied = core::ptr::null_mut();
        if ReadProcessMemory(
            GetCurrentProcess(),
            from,
            to.as_mut_ptr().cast(),
            len,
            copied,
        ) == 0
        {
            return false;
        }
    }
    true
}

/// Gives the free memory of the C library's heap back to the system, as much of it as that does: glibc's `malloc_trim`, macOS's `malloc_zone_pressure_relief` and, of what Windows'
/// heaps keep ready, `HeapOptimizeResources`. Nothing with another C library on Linux.
pub fn trim_heap() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    // SAFETY: it takes each arena's lock itself and gives back only free memory: any thread may call it at any time, as glibc documents.
    unsafe {
        libc::malloc_trim(0);
    }
    #[cfg(target_os = "macos")]
    // SAFETY: as Apple's `malloc.h` declares it: of all zones, for a null one, and all that there is, for 0. Any thread may call it at any time.
    unsafe {
        unsafe extern "C" {
            fn malloc_zone_pressure_relief(zone: *mut core::ffi::c_void, goal: usize) -> usize;
        }
        malloc_zone_pressure_relief(core::ptr::null_mut(), 0);
    }
    #[cfg(windows)]
    // SAFETY: of all of the process's heaps, for a null one, with the structure that the call asks for. Any thread may call it at any time.
    unsafe {
        use windows_sys::Win32::System::Memory::{HeapOptimizeResources, HeapSetInformation};
        use windows_sys::Win32::System::SystemServices::{
            HEAP_OPTIMIZE_RESOURCES_CURRENT_VERSION, HEAP_OPTIMIZE_RESOURCES_INFORMATION,
        };
        let how = HEAP_OPTIMIZE_RESOURCES_INFORMATION {
            Version: HEAP_OPTIMIZE_RESOURCES_CURRENT_VERSION,
            Flags: 0,
        };
        let (none, size) = (core::ptr::null_mut(), size_of_val(&how));
        HeapSetInformation(none, HeapOptimizeResources, (&raw const how).cast(), size);
    }
}

/// The calling thread's own number, never 0, which no other thread has as long as any of this one's code runs: where the system keeps what it knows of the thread. (The address of a thread-local variable is
/// another thread's before that on macOS, which frees them while the last of a thread's code is still to run: what's called for its keys' values.)
///
/// Whoever frees a block asks for it: so it's no call.
#[inline(always)]
pub fn this_thread() -> usize {
    let its: usize;
    // SAFETY: each reads a register, or a word that the system has written before the thread runs any code, and writes nothing.
    unsafe {
        // the thread control block's own address (the x86-64 TLS ABI)
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        core::arch::asm!("mov {}, qword ptr fs:[0]", out(reg) its, options(nostack, readonly, preserves_flags, pure));
        #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
        core::arch::asm!("mrs {}, tpidr_el0", out(reg) its, options(nostack, nomem, preserves_flags, pure));
        // what `pthread_self` gives, which is the first of the values that a thread has by its keys
        #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
        core::arch::asm!("mov {}, qword ptr gs:[0]", out(reg) its, options(nostack, readonly, preserves_flags, pure));
        // where these values are (the lowest three bits can say on which processor the thread runs: dyld's code for a thread-local variable takes them off, too)
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        core::arch::asm!("mrs {0}, tpidrro_el0", "and {0}, {0}, #-8", out(reg) its, options(nostack, nomem, preserves_flags, pure));
        // `NtCurrentTeb`
        #[cfg(all(windows, target_arch = "x86_64"))]
        core::arch::asm!("mov {}, qword ptr gs:[0x30]", out(reg) its, options(nostack, readonly, preserves_flags, pure));
    }
    its
}

/// The size of a page of memory, in bytes.
pub fn page_size() -> usize {
    #[cfg(unix)]
    // SAFETY: `sysconf` has no preconditions.
    let n = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    #[cfg(windows)]
    // SAFETY: `SYSTEM_INFO` is a plain C struct, which `GetSystemInfo` fills in.
    let n = unsafe {
        use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
        let mut info: SYSTEM_INFO = core::mem::zeroed();
        GetSystemInfo(&mut info);
        info.dwPageSize
    };
    usize::try_from(n)
        .ok()
        .filter(|n| n.is_power_of_two())
        .expect("a page has a size")
}

#[cfg(test)]
mod tests {
    /// Whether the test `test` (its full name) goes on: it does in a process of its own, where no other test starts programs. In the tests' own process that one has run when this is false.
    pub(crate) fn goes_on_alone(test: &str) -> bool {
        const ALONE: &str = "THIS_TEST_ALONE";
        if std::env::var_os(ALONE).is_some() {
            return true;
        }
        let mut its = std::process::Command::new(std::env::current_exe().unwrap());
        let its = its
            .args(["--exact", test])
            .env(ALONE, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&its.stdout);
        assert!(its.status.success() && said.contains("1 passed"), "{its:?}");
        false
    }

    /// spec 044 FR51: what a program on Windows is given for its variables is in the order in which Windows looks for them, whatever order they came in; of two names that are one to it the first stays first.
    #[test]
    #[cfg(windows)]
    fn a_program_s_variables_are_in_order() {
        let given = [
            ("windir", "w"),
            ("_b", "1"),
            ("Path", "p"),
            ("PATH", "q"),
            ("a", ""),
            ("SLEAN", "s"),
        ];
        let block = String::from_utf16(&super::as_one_block(given)).unwrap();
        assert_eq!(block, "a=\0Path=p\0PATH=q\0SLEAN=s\0windir=w\0_b=1\0\0");
        assert_eq!(super::as_one_block([("", ""); 0]), [0, 0]);
    }

    /// spec 010 FR116: a processor that a thread of this process is at isn't one that has nothing to do, on every system.
    #[test]
    fn a_processor_with_a_thread_at_it_has_something_to_do() {
        use std::sync::atomic::{AtomicBool, Ordering};
        use std::time::{Duration, Instant};
        let n = super::processors_online().expect("some");
        let (mut load, mut all) = (super::Load::new(), Vec::new());
        static IS_OVER: AtomicBool = AtomicBool::new(false);
        let spins = || {
            while !IS_OVER.load(Ordering::Relaxed) {
                core::hint::spin_loop();
            }
        };
        let others: Vec<_> = (1..n)
            .map(|_| std::thread::Builder::new().spawn(spins).unwrap())
            .collect();
        // (from now on, however long it took to start them)
        let end = Instant::now() + Duration::from_millis(400);
        while Instant::now() < end {
            std::thread::sleep(super::Load::HOLDS);
            all.push(load.idle(n).expect("the system says it"));
        }
        IS_OVER.store(true, Ordering::Relaxed);
        others.into_iter().for_each(|t| t.join().unwrap());
        // (the first ones as the last threads begin; and this one sleeps)
        all.sort_unstable();
        assert!(all[all.len() / 2] <= 1 + n / 4, "of {n}: {all:?}");
    }

    /// spec 010 FR116: what the processors of macOS and Windows have done is told in steps, all together: so many of them have nothing to do as that's a part of the whole time, also past the end of
    /// the numbers.
    #[test]
    fn so_many_have_nothing_to_do_as_the_time_says() {
        let of = |last: [u32; 2], now: [u32; 2]| {
            let [last, now] = [last, now].map(|[idle, all]| super::Spent { idle, all });
            now.idle_since(last, 8)
        };
        assert_eq!(of([100, 1000], [116, 1016]), Some(8));
        assert_eq!(of([100, 1000], [100, 1016]), Some(0));
        assert_eq!(of([100, 1000], [105, 1016]), Some(3), "2.5 of them");
        assert_eq!(of([100, 1000], [104, 1016]), Some(2));
        assert_eq!(of([u32::MAX - 3, u32::MAX - 7], [4, 8]), Some(4));
        assert_eq!(of([100, 1000], [100, 1000]), None);
    }

    /// spec 044 FR35: a process's own memory counts what is swapped out; in a sandbox whose `/proc` doesn't say which
    /// pages are files', all of them.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_processs_own_memory_counts_what_is_swapped_out() {
        let own = |status: &str| super::held_as_status_says(status).map(|h| h.own >> 10);
        let status = "Name:\tlake\nVmHWM:\t 9500 kB\nVmRSS:\t 9000 kB\nRssAnon:\t 5000 kB\nVmSwap:\t 3000 kB\n";
        assert_eq!(own(status), Some(8000));
        assert_eq!(own("VmRSS:\t 9000 kB\nRssAnon:\t 5000 kB\n"), Some(5000));
        assert_eq!(own("VmRSS:\t 9000 kB\n"), Some(9000));
        assert_eq!(own("Name:\tzombie\n"), None);
    }

    /// spec 010 FR65: a thread that runs on another stack than the one that the system names for it gives nothing back. (All memory between the two was gone, the
    /// frames of the thread's own stack among it, to which it goes back here.)
    #[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "x86_64"))]
    #[test]
    fn a_thread_on_another_stack_gives_nothing_back() {
        std::thread_local! {
            static THERE: core::cell::Cell<Option<(usize, Option<usize>, bool)>> = const { core::cell::Cell::new(None) };
        }
        extern "C" fn there() {
            let at = super::stack_pointer();
            THERE.set(Some((at, super::end_stack_below(0), super::whole_stack())));
        }
        // (there before the thread: so the thread's own stack lies below it)
        let mut other = std::vec![0xA5_u8; 4 << 20];
        let thread = std::thread::Builder::new().stack_size(8 << 20);
        let run = move || {
            let mine = [0x5A_u8; 4096];
            // SAFETY: two contexts of this thread's, on whose second one, with a stack of its own, `there` runs once and returns to the first.
            unsafe {
                let mut first: libc::ucontext_t = core::mem::zeroed();
                let mut second: libc::ucontext_t = core::mem::zeroed();
                assert_eq!(libc::getcontext(&mut second), 0);
                second.uc_stack.ss_sp = other.as_mut_ptr().cast();
                second.uc_stack.ss_size = other.len();
                second.uc_link = &mut first;
                libc::makecontext(&mut second, there, 0);
                assert_eq!(libc::swapcontext(&mut first, &second), 0);
            }
            let (at, ends, is_whole) = THERE.get().expect("it ran");
            assert!(other.as_ptr_range().contains(&(at as *const u8)));
            assert_eq!((ends, is_whole), (None, true));
            assert!(core::hint::black_box(&mine).iter().all(|&b| b == 0x5A));
            // (and on its own one it does)
            let low = super::end_stack_below(0).expect("8 MiB, and nothing on them");
            assert!((super::stack_pointer() - (256 << 10)..super::stack_pointer()).contains(&low));
            assert!(super::whole_stack());
        };
        thread.spawn(run).unwrap().join().unwrap();
    }

    /// spec 010 FR116: a stack that ends earlier has as much as was asked for, also where it had grown further before; and once it's whole again it grows as far as before.
    #[test]
    fn a_stack_that_ended_earlier_grows_again() {
        /// Calls itself until it has used `much` of the stack from `top` on, and writes to all of that.
        #[inline(never)]
        fn uses(top: usize, much: usize) -> usize {
            let mut frame = [0_u8; 2048];
            core::hint::black_box(&mut frame).fill(1);
            match top - super::stack_pointer() < much {
                true => uses(top, much) + usize::from(core::hint::black_box(&frame)[7]),
                false => 0,
            }
        }
        const MIB: usize = 1 << 20;
        let run = |grows_first: bool| {
            let here = super::stack_pointer();
            if grows_first {
                uses(here, 24 * MIB);
            }
            for much in [4, 8, 2, 16] {
                let low = super::end_stack_below(much * MIB).expect("32 MiB, and nothing on them");
                let left = super::stack_pointer() - low;
                assert!((0..64 << 10).contains(&left.abs_diff(much * MIB)), "{left}");
                assert!(uses(here, (much - 1) * MIB) > 256);
                assert!(super::whole_stack());
                assert!(uses(here, 24 * MIB) > 1024);
            }
            let (low, _) = super::stack().expect("its stack");
            assert!(low + 24 * MIB < here);
        };
        for grows_first in [false, true] {
            let thread = std::thread::Builder::new().stack_size(32 * MIB);
            let ended = thread.spawn(move || run(grows_first)).unwrap().join();
            ended.unwrap();
        }
    }

    /// spec 010 FR65: a thread's stack holds its frames, has at least the size that was asked for, and is another one
    /// on each of the threads alive at once.
    #[test]
    fn a_thread_is_on_the_stack_that_the_system_names() {
        let asked = 3 << 20;
        let all_there = std::sync::Arc::new(std::sync::Barrier::new(4));
        let threads = [(); 4].map(|()| {
            let all_there = all_there.clone();
            let run = move || {
                let (low, size) = super::stack().expect("its stack");
                assert!((low..low + size).contains(&super::stack_pointer()));
                assert!(size >= asked, "{size}");
                all_there.wait();
                low
            };
            let thread = std::thread::Builder::new().stack_size(asked);
            thread.spawn(run).unwrap()
        });
        let mut lows = threads.map(|t| t.join().unwrap()).to_vec();
        lows.sort();
        lows.dedup();
        assert_eq!(lows.len(), 4);
    }

    /// spec 010 FR58: the machine has all the processors that this process may use.
    #[test]
    fn a_process_uses_some_of_the_machines_processors() {
        let used = std::thread::available_parallelism().unwrap().get();
        assert!(super::processors_online().expect("a number") >= used);
    }

    /// spec 010 FR21: there is room for a stack of Lean's, and for no more than an address can name.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn there_is_room_for_what_fits() {
        assert!(super::has_room_for(1 << 30));
        assert!(!super::has_room_for(1 << 62));
    }

    /// spec 010 FR29: a thread has its number until the last of its code has run: also in what's called with its keys' values at its end, when macOS has given the memory of its thread-local variables back. And no
    /// other one has it meanwhile.
    #[cfg(unix)]
    #[test]
    fn a_thread_has_its_number_until_its_end() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        static AT_THE_END: AtomicUsize = AtomicUsize::new(0);
        extern "C" fn ends(_: *mut libc::c_void) {
            AT_THE_END.store(super::this_thread(), Ordering::SeqCst);
        }
        let runs = || {
            let mut key = 0;
            // SAFETY: a key of this test's own, which stays, and a value that nobody reads.
            unsafe {
                assert_eq!(libc::pthread_key_create(&mut key, Some(ends)), 0);
                assert_eq!(libc::pthread_setspecific(key, (&raw const key).cast()), 0);
            }
            let its = super::this_thread();
            assert_eq!(its, core::hint::black_box(super::this_thread()));
            its
        };
        let its = std::thread::spawn(runs).join().unwrap();
        assert_ne!(its, 0);
        assert_ne!(its, super::this_thread());
        assert_eq!(AT_THE_END.load(Ordering::SeqCst), its);
    }
}
