//! What ends a process of a wrong program: signals on Linux and macOS, exceptions on Windows. And what the kernel tells the handler of a signal: where the thread was, and what was wrong with the memory that
//! it wanted.

use core::sync::atomic::{AtomicUsize, Ordering};

/// The number by which a process ends that ends itself (`abort`): of a signal, or on Windows of the exception that it has for all that's found wrong by the program itself
/// (`STATUS_STACK_BUFFER_OVERRUN`).
#[cfg(unix)]
pub const ABORT: i32 = libc::SIGABRT;
/// As on the other systems.
#[cfg(windows)]
pub const ABORT: i32 = windows_sys::Win32::Foundation::STATUS_STACK_BUFFER_OVERRUN;

/// How such a number is said, and to which base.
pub const SAID: (&str, u32) = match cfg!(windows) {
    true => (" (exception 0x", 16),
    false => (" (signal ", 10),
};

/// What such a number stands for, in words.
pub fn called(number: i32) -> &'static str {
    #[cfg(unix)]
    use libc::{
        SIGABRT as ABORTS, SIGFPE as DIVIDES, SIGILL as IS_NONE, SIGSEGV as NOWHERE,
        SIGTRAP as TRAPS,
    };
    #[cfg(windows)]
    use windows_sys::Win32::Foundation::{
        EXCEPTION_ACCESS_VIOLATION as NOWHERE, EXCEPTION_BREAKPOINT as TRAPS,
        EXCEPTION_ILLEGAL_INSTRUCTION as IS_NONE, EXCEPTION_INT_DIVIDE_BY_ZERO as DIVIDES,
        STATUS_STACK_BUFFER_OVERRUN as ABORTS,
    };
    match number {
        ABORTS => "SIGABRT",
        DIVIDES => "a division by zero",
        IS_NONE => "an illegal instruction",
        NOWHERE => "a segmentation fault",
        TRAPS => "a trap",
        _ => "a bus error",
    }
}

/// Who is told ([`before_the_end`]).
static TOLD: AtomicUsize = AtomicUsize::new(0);

fn tells(number: i32) {
    let told = TOLD.load(Ordering::Acquire);
    if told != 0 {
        // SAFETY: a function of this type is all that's ever there.
        let told: fn(i32) = unsafe { core::mem::transmute(told) };
        told(number);
    }
}

/// From now on `told` is called, on the thread that has done it, before the process ends of what a wrong program does: it aborts, comes to an instruction that's none, a division without a result, a trap. It gets
/// the signal's number, or the exception's. Where it returns the process ends as if nobody had handled that. (For an address that isn't there and for a stack that has run over there's a handler already, but where
/// the instruction is one of Windows' own libraries.)
pub fn before_the_end(told: fn(i32)) {
    TOLD.store(told as usize, Ordering::Release);
    #[cfg(unix)]
    // SAFETY: a handler that does what one may, and as the one that `told` is.
    unsafe {
        // (On ARM64 a C compiler's trap is `SIGTRAP`.)
        for signal in [libc::SIGABRT, libc::SIGILL, libc::SIGFPE, libc::SIGTRAP] {
            let mut action: libc::sigaction = core::mem::zeroed();
            action.sa_flags = libc::SA_ONSTACK;
            action.sa_sigaction = on_signal as *const () as usize;
            libc::sigaction(signal, &action, core::ptr::null_mut());
        }
    }
    #[cfg(windows)]
    windows::before_the_end();
}

/// The calling thread gets each signal again. (Before macOS' `abort` raises its own it has all other threads of the process get none any more.)
pub fn takes_signals() {
    #[cfg(unix)]
    // SAFETY: the calling thread's own signal mask, from a set that's made here.
    unsafe {
        let mut none: libc::sigset_t = core::mem::zeroed();
        libc::sigemptyset(&mut none);
        libc::pthread_sigmask(libc::SIG_SETMASK, &none, core::ptr::null_mut());
    }
}

#[cfg(unix)]
extern "C" fn on_signal(signal: core::ffi::c_int) {
    tells(signal);
    // The process ends by it, as if nobody had handled it. (It wouldn't come again by itself where somebody has sent it, nor for a trap on x86-64, whose instruction is behind the thread by then. This one waits until
    // the handler has returned.)
    // SAFETY: async-signal-safe.
    unsafe {
        libc::signal(signal, libc::SIG_DFL);
        libc::raise(signal);
    }
}

/// Whether the exception `number` ends a process that nobody handles it in: a wrong address, or an instruction that's wrong. (There are others, of which Windows' own libraries and C++ make use.)
#[cfg(windows)]
pub fn ends_the_process(number: i32) -> bool {
    use windows_sys::Win32::Foundation as f;
    [
        f::EXCEPTION_ACCESS_VIOLATION,
        f::EXCEPTION_IN_PAGE_ERROR,
        f::EXCEPTION_DATATYPE_MISALIGNMENT,
        f::EXCEPTION_ILLEGAL_INSTRUCTION,
        f::EXCEPTION_PRIV_INSTRUCTION,
        f::EXCEPTION_INT_DIVIDE_BY_ZERO,
        f::EXCEPTION_INT_OVERFLOW,
        f::EXCEPTION_BREAKPOINT,
    ]
    .contains(&number)
}

/// What's said last where memory was there and didn't allow what the thread wanted (`may_not`).
pub const NOT_ALLOWED: &[u8] = b"\nAn access that this memory doesn't allow. (What is read of a module's file is read-only: unsafe or \
foreign code may have written into an object that isn't its own.) Aborting.\n";

/// Whether the exception came as the memory that the thread wanted is there, and not for what it wanted: a page that nobody can write, or none can read.
///
/// # Safety
/// `info` is what Windows gave its handler.
#[cfg(windows)]
pub unsafe fn may_not(
    info: *const windows_sys::Win32::System::Diagnostics::Debug::EXCEPTION_POINTERS,
) -> bool {
    use windows_sys::Win32::Foundation::EXCEPTION_ACCESS_VIOLATION;
    use windows_sys::Win32::System::Memory as mem;
    // SAFETY: the caller's contract; and a question about an address, which needn't be one.
    unsafe {
        let its = &*(*info).ExceptionRecord;
        if its.ExceptionCode != EXCEPTION_ACCESS_VIOLATION || its.NumberParameters < 2 {
            return false;
        }
        let mut there: mem::MEMORY_BASIC_INFORMATION = core::mem::zeroed();
        // (the first says whether it was a read, a write or a jump, the second where)
        let at = its.ExceptionInformation[1] as *const core::ffi::c_void;
        mem::VirtualQuery(at, &mut there, size_of_val(&there)) != 0
            && there.State == mem::MEM_COMMIT
    }
}

#[cfg(windows)]
mod windows {
    use super::{ABORT, AtomicUsize, Ordering, tells};
    use windows_sys::Win32::System::Diagnostics::Debug as debug;

    /// Who had what nobody takes before, 0 for nobody.
    static BEFORE: AtomicUsize = AtomicUsize::new(0);

    pub fn before_the_end() {
        unsafe extern "C" {
            /// The C library's.
            fn signal(which: core::ffi::c_int, handler: usize) -> usize;
        }
        /// `SIGABRT`, which that library's `abort` raises before it ends the process.
        const ABORTS: core::ffi::c_int = 22;
        extern "C" fn on_abort(_: core::ffi::c_int) {
            // (That library asks a handler once, and another thread may abort while this one is at it.)
            // SAFETY: this function again.
            unsafe { signal(ABORTS, on_abort as *const () as usize) };
            tells(ABORT);
        }
        // SAFETY: two handlers, functions of this program's.
        unsafe {
            signal(ABORTS, on_abort as *const () as usize);
            if let Some(before) = debug::SetUnhandledExceptionFilter(Some(on_what_nobody_takes)) {
                BEFORE.store(before as usize, Ordering::Release);
            }
        }
    }

    /// Windows asks this one last. (Its own libraries take some of what they do themselves, so that one can't say it of these before.)
    unsafe extern "system" fn on_what_nobody_takes(info: *const debug::EXCEPTION_POINTERS) -> i32 {
        // SAFETY: what Windows gives its handler; and a function of this type is all that's there.
        unsafe {
            let number = (*(*info).ExceptionRecord).ExceptionCode;
            if super::ends_the_process(number) {
                if super::may_not(info) {
                    crate::says(super::NOT_ALLOWED);
                }
                tells(number);
            }
            match BEFORE.load(Ordering::Acquire) {
                0 => debug::EXCEPTION_CONTINUE_SEARCH,
                before => {
                    type Filter =
                        unsafe extern "system" fn(*const debug::EXCEPTION_POINTERS) -> i32;
                    core::mem::transmute::<usize, Filter>(before)(info)
                }
            }
        }
    }
}

#[cfg(unix)]
use core::ffi::c_void;

/// The address of the instruction at which the handler was called.
#[cfg(unix)]
///
/// # Safety
/// `context` is what the kernel gave the handler.
pub unsafe fn stopped_at(context: *const c_void) -> usize {
    // SAFETY: the kernel's own context (the caller's contract), and on macOS where that says that the registers are.
    let at = unsafe {
        let of = &(*context.cast::<libc::ucontext_t>()).uc_mcontext;
        #[cfg(all(not(target_vendor = "apple"), target_arch = "x86_64"))]
        let at = of.gregs[libc::REG_RIP as usize];
        #[cfg(all(not(target_vendor = "apple"), target_arch = "aarch64"))]
        let at = of.pc;
        #[cfg(all(target_vendor = "apple", target_arch = "x86_64"))]
        let at = (**of).__ss.__rip;
        #[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
        let at = (**of).__ss.__pc;
        at
    };
    at as usize
}

#[cfg(unix)]
/// Whether `signal` came as the memory that the thread wanted is there, and not for what it wanted: a page that nobody can write, and on Linux also one that nobody can read.
///
/// # Safety
/// `info` and `context` are what the kernel gave the handler of `signal`.
pub unsafe fn may_not(signal: i32, info: *const libc::siginfo_t, context: *const c_void) -> bool {
    #[cfg(not(target_vendor = "apple"))]
    {
        /// `SEGV_ACCERR`
        const NOT_ALLOWED: i32 = 2;
        let _ = context;
        // SAFETY: the caller's contract.
        signal == libc::SIGSEGV && unsafe { (*info).si_code } == NOT_ALLOWED
    }
    // (`SIGSEGV` comes there where nothing is mapped, and `SIGBUS` for all else, a page of a file that has become shorter among it: so it's asked what the processor said, whether it was a write)
    #[cfg(target_vendor = "apple")]
    {
        let _ = info;
        // SAFETY: the kernel's own context, and where that says that the registers are.
        let was = unsafe { &(*(*context.cast::<libc::ucontext_t>()).uc_mcontext).__es };
        #[cfg(target_arch = "x86_64")]
        let writes = was.__err & 1 << 1 != 0;
        #[cfg(target_arch = "aarch64")]
        let writes = was.__esr & 1 << 6 != 0;
        signal == libc::SIGBUS && writes
    }
}
