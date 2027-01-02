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
    use windows_sys::Win32::System::Memory as mem;
    // SAFETY: the caller's contract; and a question about an address, which needn't be one.
    unsafe {
        let Some(at) = wanted(info) else {
            return false;
        };
        let mut there: mem::MEMORY_BASIC_INFORMATION = core::mem::zeroed();
        mem::VirtualQuery(
            at as *const core::ffi::c_void,
            &mut there,
            size_of_val(&there),
        ) != 0
            && there.State == mem::MEM_COMMIT
    }
}

/// Where the thread wanted something of memory that it can't have, by an exception of Windows': an address in memory that is there and not for that, or where nothing is. `None` for any other exception.
///
/// # Safety
/// `info` is what Windows gave its handler.
#[cfg(windows)]
pub unsafe fn wanted(
    info: *const windows_sys::Win32::System::Diagnostics::Debug::EXCEPTION_POINTERS,
) -> Option<usize> {
    use windows_sys::Win32::Foundation::EXCEPTION_ACCESS_VIOLATION;
    // SAFETY: the caller's contract.
    let its = unsafe { &*(*info).ExceptionRecord };
    let is = its.ExceptionCode == EXCEPTION_ACCESS_VIOLATION && its.NumberParameters >= 2;
    is.then(|| its.ExceptionInformation[1])
}

/// The signal that comes where somebody reads at an address that has memory which nobody can read.
#[cfg(unix)]
pub const CLOSED: i32 = match cfg!(target_vendor = "apple") {
    true => libc::SIGBUS,
    false => libc::SIGSEGV,
};

/// Whether somebody hears of such a read before any signal's handler does: who has an exception port of the process's or of the calling thread's for it. The kernel asks him first, and sends the signal only if he says that
/// it isn't his. A process has such a port from a library that sets one, and from whoever started it, which no library's names say. (Tried on macOS 15.8.)
#[cfg(target_vendor = "apple")]
#[allow(
    deprecated,
    reason = "libc's own binding, which names another crate for more of them"
)]
pub fn is_asked_before_signals() -> bool {
    use libc::{kern_return_t, mach_port_t};
    /// `EXC_MASK_BAD_ACCESS`
    const BAD_ACCESS: u32 = 1 << 1;
    /// As many entries as the kernel gives at the most: one for each kind of exception that has another port.
    const MOST: usize = 32;
    type Each<T> = *mut [T; MOST];
    type Ask = unsafe extern "C" fn(
        mach_port_t,
        u32,
        Each<u32>,
        *mut u32,
        Each<mach_port_t>,
        Each<i32>,
        Each<i32>,
    ) -> kern_return_t;
    unsafe extern "C" {
        fn task_get_exception_ports(
            task: mach_port_t,
            kinds: u32,
            of: Each<u32>,
            many: *mut u32,
            ports: Each<mach_port_t>,
            how: Each<i32>,
            states: Each<i32>,
        ) -> kern_return_t;
        fn thread_get_exception_ports(
            thread: mach_port_t,
            kinds: u32,
            of: Each<u32>,
            many: *mut u32,
            ports: Each<mach_port_t>,
            how: Each<i32>,
            states: Each<i32>,
        ) -> kern_return_t;
        fn mach_port_deallocate(task: mach_port_t, port: mach_port_t) -> kern_return_t;
    }
    /// What stands for a port whose owner is gone.
    const DEAD: mach_port_t = mach_port_t::MAX;
    let has_one = |ask: Ask, of: mach_port_t| {
        let (mut kinds, mut ports) = ([0; MOST], [0; MOST]);
        let (mut how, mut states, mut many) = ([0; MOST], [0; MOST], MOST as u32);
        // SAFETY: room for as many entries as `many` says, of which the kernel fills some and says how many.
        let got = unsafe {
            ask(
                of,
                BAD_ACCESS,
                &mut kinds,
                &mut many,
                &mut ports,
                &mut how,
                &mut states,
            )
        };
        let theirs = ports.iter().take(many as usize).filter(|port| **port != 0);
        let any = theirs.fold(false, |_, port| {
            if *port != DEAD {
                // SAFETY: a right that this process was just given with the answer, which goes back.
                unsafe { mach_port_deallocate(libc::mach_task_self(), *port) };
            }
            true
        });
        // (where the kernel doesn't say it, as if somebody had one)
        got != libc::KERN_SUCCESS || any
    };
    // SAFETY: the calling process and the calling thread, by numbers that stay theirs.
    let (task, thread) = unsafe {
        let thread = libc::pthread_mach_thread_np(libc::pthread_self());
        (libc::mach_task_self(), thread)
    };
    has_one(task_get_exception_ports, task) || has_one(thread_get_exception_ports, thread)
}

/// Linux has no such thing.
#[cfg(all(unix, not(target_vendor = "apple")))]
pub fn is_asked_before_signals() -> bool {
    false
}

/// Whether somebody is told of each signal of the process, or of each exception, before it is: a debugger that has started it, or `strace`. Or Valgrind runs it, which takes a read where nobody can for an error, whatever becomes of
/// it. (Who watches a process on macOS has a port: [`is_asked_before_signals`].)
pub fn is_watched() -> bool {
    #[cfg(target_os = "linux")]
    return is_traced() || is_in_valgrind();
    #[cfg(target_vendor = "apple")]
    return false;
    // SAFETY: a question without arguments.
    #[cfg(windows)]
    return unsafe { windows_sys::Win32::System::Diagnostics::Debug::IsDebuggerPresent() } != 0;
}

/// By the kernel's word: which process has asked for this one's signals, 0 for none.
#[cfg(target_os = "linux")]
fn is_traced() -> bool {
    let says = std::fs::read("/proc/self/status").unwrap_or_default();
    let mut lines = says.split(|b| *b == b'\n');
    let who = lines.find_map(|line| line.strip_prefix(b"TracerPid:"));
    who.is_some_and(|who| who.trim_ascii() != b"0")
}

/// By Valgrind's: it takes these instructions, which do nothing together, for a question (`RUNNING_ON_VALGRIND` in its `valgrind.h`), and puts the answer into a register. A processor leaves what's there.
#[cfg(target_os = "linux")]
fn is_in_valgrind() -> bool {
    /// `VG_USERREQ__RUNNING_ON_VALGRIND`, and five numbers that it has no use for.
    static QUESTION: [usize; 6] = [0x1001, 0, 0, 0, 0, 0];
    let answer: usize;
    // SAFETY: a register that's turned once around twice, and one that's put into itself: both are what they were. Valgrind reads the question.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!("rol rdi, 3", "rol rdi, 13", "rol rdi, 61", "rol rdi, 51", "xchg rbx, rbx",
            in("rax") &raw const QUESTION, inout("rdx") 0usize => answer, options(readonly, nostack));
    }
    // SAFETY: as above.
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!("ror x12, x12, #3", "ror x12, x12, #13", "ror x12, x12, #51", "ror x12, x12, #61", "orr x10, x10, x10",
            in("x4") &raw const QUESTION, inout("x3") 0usize => answer, options(readonly, nostack));
    }
    answer != 0
}

/// Where the thread wanted something of memory that is there and not for that, a read or a write, by the signal that it got for it. `None` for any other signal. (Who sends one himself may have any number there on
/// Linux.)
///
/// # Safety
/// `info` is what the kernel gave the handler of `signal`.
#[cfg(unix)]
pub unsafe fn wanted(signal: i32, info: *const libc::siginfo_t) -> Option<usize> {
    /// `SEGV_ACCERR`
    const NOT_ALLOWED: i32 = 2;
    // SAFETY: the caller's contract.
    let (why, at) = unsafe { ((*info).si_code, (*info).si_addr().addr()) };
    (signal == CLOSED && (cfg!(target_vendor = "apple") || why == NOT_ALLOWED)).then_some(at)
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
        let _ = context;
        // SAFETY: the caller's contract.
        unsafe { wanted(signal, info) }.is_some()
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
