//! What the kernel tells the handler of a signal: where the thread was, and what was wrong with the memory that it wanted.

use core::ffi::c_void;

/// The address of the instruction at which the handler was called.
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
