//! A readable error on stack overflow: a SIGSEGV/SIGBUS handler on Unix (running on an alternate
//! signal stack) and a vectored exception handler (`EXCEPTION_STACK_OVERFLOW`) on Windows that
//! aborts with "Stack overflow detected. Aborting.". Ported from `src/runtime/stack_overflow.cpp`
//! (Lean 4, Apache 2.0), itself a port of Rust's `std::sys::pal::*::stack_overflow`.

#[cfg(unix)]
use core::ffi::c_void;

/// The stack that a thread runs on, for the end of a run on it.
#[cfg(unix)]
#[derive(Clone, Copy)]
pub(crate) struct Stack {
    /// Its lowest address, 0 when not noted.
    pub(crate) low: usize,
    /// Whether the system said that, or whoever made the stack.
    pub(crate) said: bool,
    /// An address near the first frame on it.
    pub(crate) first: usize,
}

#[cfg(unix)]
thread_local! {
    static STACK: core::cell::Cell<Stack> = const {
        core::cell::Cell::new(Stack { low: 0, said: false, first: 0 })
    };
}

/// Notes where the calling thread's stack ends, which the handler then reads instead of asking the
/// C library, whose answer allocates: a stack can overflow in the allocator. Called as the thread
/// starts.
#[cfg(unix)]
pub(crate) fn note_stack() {
    let here = 0u8;
    STACK.set(Stack {
        low: slean_base::stack::low(),
        said: slean_base::stack::noted_low().is_some(),
        first: (&raw const here).addr().max(STACK.get().first),
    });
}

/// The stack that the calling thread runs on.
#[cfg(unix)]
pub(crate) fn noted_stack() -> Stack {
    if STACK.get().low == 0 {
        note_stack();
    }
    STACK.get()
}

/// The calling thread goes on on `stack` ([`crate::second_stack`]).
#[cfg(unix)]
pub(crate) fn set_noted_stack(stack: Stack) {
    STACK.set(stack);
}

/// How much of a stopped thread's stack stays beside what others may read: frames whose size is not
/// known to the byte.
#[cfg(target_os = "linux")]
const KEPT: usize = 64 * 1024;

/// spec 044 FR10: gives back the memory of the calling thread's stack, a runaway recursion's 1 GiB:
/// the thread never runs again. What other threads may read stays: the frames from its innermost
/// scope up ([`slean_base::sync::scope`]), and the thread's own data above its first frame. Usable
/// in a signal handler.
#[cfg(target_os = "linux")]
pub(crate) fn give_back_stack() {
    let Ok(Stack {
        low,
        first,
        said: true,
    }) = STACK.try_with(core::cell::Cell::get)
    else {
        return;
    };
    let here = 0u8;
    let here = (&raw const here).addr();
    // (a stack overflow's handler runs on a stack of its own)
    let used = (low..first).contains(&here).then_some(here);
    let kept_from = [Some(first), used, slean_base::sync::lent_above()];
    let kept_from = kept_from.into_iter().flatten().min().unwrap_or(first);
    // SAFETY: `sysconf` has no preconditions.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    let end = kept_from.saturating_sub(KEPT) / page * page;
    if end > low {
        // SAFETY: whole pages of the calling thread's own stack, below every frame that is used
        // again or read by another thread.
        unsafe { libc::madvise(low as *mut c_void, end - low, libc::MADV_DONTNEED) };
    }
}

#[cfg(unix)]
fn is_within_stack_guard(addr: *mut c_void) -> bool {
    let noted = STACK.try_with(core::cell::Cell::get);
    let (low, said) = match noted {
        Ok(on) if on.low != 0 => (on.low, on.said),
        // (a thread that nobody noted: asked for it now, the system may allocate, and it is all there is)
        _ => {
            let low = slean_base::stack::low();
            (low, slean_base::stack::noted_low().is_some())
        }
    };
    // (Where nobody said it, the end is some frames above what is taken for it, and nothing but the guard faults between
    // the two.)
    let above = if said { 0 } else { slean_base::stack::MARGIN };
    // close enough; the actual guard might be bigger, but it's unlikely a Lean function will
    // have stack frames that big. The stack guard is *below* the stack.
    // SAFETY: `sysconf` has no preconditions.
    let guard = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    low.wrapping_sub(guard) <= addr as usize && (addr as usize) < low + above
}

/// The address of the instruction a signal's context stopped at (0 where unknown).
///
/// # Safety
/// `context` is what the kernel gave a signal handler.
#[cfg(unix)]
unsafe fn stopped_at(context: *mut c_void) -> usize {
    // SAFETY: the kernel's own context (the caller's contract).
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    let pc = unsafe {
        (*(context as *const libc::ucontext_t)).uc_mcontext.gregs[libc::REG_RIP as usize] as usize
    };
    // SAFETY: as above.
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    let pc = unsafe { (*(context as *const libc::ucontext_t)).uc_mcontext.pc as usize };
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )))]
    let pc = {
        let _ = context;
        0
    };
    pc
}

#[cfg(unix)]
extern "C" fn segv_handler(signum: i32, info: *mut libc::siginfo_t, context: *mut c_void) {
    // SAFETY: the kernel calls this handler (installed with SA_SIGINFO) with a valid `info` and
    // context; `write`, `abort` and `sigaction` are async-signal-safe; an all-zero `sigaction`
    // (integers, a signal mask, a handler address) is a valid value.
    unsafe {
        if is_within_stack_guard((*info).si_addr()) {
            slean_base::crash::note("stack overflow", b"");
            let msg = b"\nStack overflow detected. Aborting.\n";
            // spec 044 FR10: in a session, only the session ends
            if !crate::stop::in_system_code(stopped_at(context)) {
                crate::stop::stop(crate::stop::ABORTED, msg);
            }
            libc::write(2, msg.as_ptr() as *const c_void, msg.len());
            crate::runs::fatal(libc::SIGABRT, true);
            libc::abort();
        } else {
            slean_base::crash::note_signal(signum);
            crate::runs::fatal(signum, true);
            // reset the signal handler and return: the fault happens again with the default action
            let mut action: libc::sigaction = core::mem::zeroed();
            action.sa_sigaction = libc::SIG_DFL;
            libc::sigaction(signum, &action, core::ptr::null_mut());
        }
    }
}

#[cfg(windows)]
unsafe extern "system" fn veh_handler(
    info: *mut windows_sys::Win32::System::Diagnostics::Debug::EXCEPTION_POINTERS,
) -> i32 {
    use windows_sys::Win32::Foundation::EXCEPTION_STACK_OVERFLOW;
    use windows_sys::Win32::System::Diagnostics::Debug::EXCEPTION_CONTINUE_SEARCH;
    // SAFETY: Windows invokes the vectored handler with valid `info` and `ExceptionRecord`; on
    // stack overflow we write a static message to fd 2 and abort immediately.
    unsafe {
        if !info.is_null()
            && !(*info).ExceptionRecord.is_null()
            && (*(*info).ExceptionRecord).ExceptionCode == EXCEPTION_STACK_OVERFLOW
        {
            let msg = b"\nStack overflow detected. Aborting.\n";
            libc::write(
                2,
                msg.as_ptr() as *const core::ffi::c_void,
                // fits: a message of one line
                msg.len() as u32,
            );
            libc::abort();
        }
    }
    EXCEPTION_CONTINUE_SEARCH
}

/// An alternate signal stack (Unix) or guaranteed stack space (Windows) for the current thread, so
/// the handler can run on stack overflow.
pub struct StackGuard {
    #[cfg(unix)]
    stack: *mut c_void,
}

impl StackGuard {
    #[cfg(unix)]
    pub fn new() -> StackGuard {
        note_stack();
        // SAFETY: `sigaltstack` gets a block of `size` bytes from `malloc` for the calling thread;
        // the block lives until `drop` disables the alternate stack, then frees it.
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
            StackGuard { stack }
        }
    }

    #[cfg(windows)]
    pub fn new() -> StackGuard {
        let mut reserve: u32 = 64 * 1024;
        // SAFETY: `SetThreadStackGuarantee` reserves room for the vectored handler on this thread.
        unsafe {
            windows_sys::Win32::System::Threading::SetThreadStackGuarantee(&mut reserve);
        }
        StackGuard {}
    }
}

impl Default for StackGuard {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(unix)]
impl Drop for StackGuard {
    fn drop(&mut self) {
        if self.stack.is_null() {
            return;
        }
        // SAFETY: the thread's alternate stack is disabled before the block `new` gave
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

/// Lean's handler in place of the one Rust's standard library installs as a Rust program starts,
/// whose message is another ("thread ... has overflowed its stack") and which ends the process
/// where only a session should end (spec 044 FR10): slean's own binaries call this first thing in
/// `main`, before anything else could install one.
pub fn replace_rust_handler() {
    #[cfg(unix)]
    install(true);
}

/// Installs the handler, over one there already when `replace`.
#[cfg(unix)]
fn install(replace: bool) {
    for signum in [libc::SIGSEGV, libc::SIGBUS] {
        // SAFETY: `sigaction` reads the current action into a zeroed (valid) struct, then installs
        // `segv_handler`, an `extern "C"` function of the SA_SIGINFO handler's signature.
        unsafe {
            let mut action: libc::sigaction = core::mem::zeroed();
            libc::sigaction(signum, core::ptr::null(), &mut action);
            if replace || action.sa_sigaction == libc::SIG_DFL {
                action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
                action.sa_sigaction = segv_handler as *const () as usize;
                libc::sigaction(signum, &action, core::ptr::null_mut());
            }
        }
    }
}

/// Installs the handler (unless one is already set) and a stack guard for the main thread.
pub fn initialize_stack_overflow() {
    // The main thread's guard lives for the whole process.
    core::mem::forget(StackGuard::new());
    #[cfg(unix)]
    install(false);
    #[cfg(windows)]
    // SAFETY: registers `veh_handler` as a process-wide vectored exception handler (last in chain,
    // `first = 0`, matching Lean's `stack_overflow.cpp`).
    unsafe {
        windows_sys::Win32::System::Diagnostics::Debug::AddVectoredExceptionHandler(
            0,
            Some(veh_handler),
        );
    }
}
