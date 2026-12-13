//! A readable error on stack overflow: a SIGSEGV/SIGBUS handler, running on an alternate signal
//! stack, that aborts with "Stack overflow detected. Aborting." when the faulting address is in the
//! current thread's stack guard. Ported from `src/runtime/stack_overflow.cpp` (Lean 4, Apache 2.0),
//! itself a port of Rust's `std::sys::pal::unix::stack_overflow`.

use core::ffi::c_void;

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn pthread_getattr_np(thread: libc::pthread_t, attr: *mut libc::pthread_attr_t) -> i32;
}

unsafe fn is_within_stack_guard(addr: *mut c_void) -> bool {
    // SAFETY: the pthread queries read the calling thread's own stack; on Linux `attr` is a local
    // that `pthread_attr_init` initializes before `pthread_getattr_np` fills it and
    // `pthread_attr_destroy` releases it; `sysconf` has no preconditions.
    unsafe {
        // the stack's lowest address: `pthread_getattr_np`'s on Linux; on Darwin the top
        // `pthread_get_stackaddr_np` gives minus the size (as Lean's `stack_overflow.cpp`)
        #[cfg(target_os = "linux")]
        let stackaddr = {
            let mut attr: libc::pthread_attr_t = core::mem::zeroed();
            if libc::pthread_attr_init(&mut attr) != 0 {
                return false;
            }
            pthread_getattr_np(libc::pthread_self(), &mut attr);
            let mut stackaddr: *mut c_void = core::ptr::null_mut();
            let mut stacksize: libc::size_t = 0;
            libc::pthread_attr_getstack(&attr, &mut stackaddr, &mut stacksize);
            libc::pthread_attr_destroy(&mut attr);
            stackaddr
        };
        #[cfg(target_os = "macos")]
        let stackaddr = {
            let me = libc::pthread_self();
            (libc::pthread_get_stackaddr_np(me) as *mut u8)
                .wrapping_sub(libc::pthread_get_stacksize_np(me)) as *mut c_void
        };
        // close enough; the actual guard might be bigger, but it's unlikely a Lean function will
        // have stack frames that big. The stack guard is *below* the stack.
        let guard = libc::sysconf(libc::_SC_PAGESIZE) as usize;
        let lo = (stackaddr as usize).wrapping_sub(guard);
        lo <= addr as usize && (addr as usize) < stackaddr as usize
    }
}

extern "C" fn segv_handler(signum: i32, info: *mut libc::siginfo_t, _: *mut c_void) {
    // SAFETY: the kernel calls this handler (installed with SA_SIGINFO) with a valid `info`;
    // `write`, `abort` and `sigaction` are async-signal-safe; an all-zero `sigaction` (integers,
    // a signal mask, a handler address) is a valid value.
    unsafe {
        if is_within_stack_guard((*info).si_addr()) {
            let msg = b"\nStack overflow detected. Aborting.\n";
            libc::write(2, msg.as_ptr() as *const c_void, msg.len());
            libc::abort();
        } else {
            // reset the signal handler and return: the fault happens again with the default action
            let mut action: libc::sigaction = core::mem::zeroed();
            action.sa_sigaction = libc::SIG_DFL;
            libc::sigaction(signum, &action, core::ptr::null_mut());
        }
    }
}

/// An alternate signal stack for the current thread, so the handler can run on stack overflow.
pub struct StackGuard {
    stack: *mut c_void,
}

impl StackGuard {
    pub fn new() -> StackGuard {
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
}

impl Default for StackGuard {
    fn default() -> Self {
        Self::new()
    }
}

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

/// Installs the handler (unless one is already set) and an alternate stack for the main thread.
pub fn initialize_stack_overflow() {
    // The main thread's guard lives for the whole process.
    core::mem::forget(StackGuard::new());
    for signum in [libc::SIGSEGV, libc::SIGBUS] {
        // SAFETY: `sigaction` reads the current action into a zeroed (valid) struct, then installs
        // `segv_handler`, an `extern "C"` function of the SA_SIGINFO handler's signature.
        unsafe {
            let mut action: libc::sigaction = core::mem::zeroed();
            libc::sigaction(signum, core::ptr::null(), &mut action);
            if action.sa_sigaction == libc::SIG_DFL {
                action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
                action.sa_sigaction = segv_handler as *const () as usize;
                libc::sigaction(signum, &action, core::ptr::null_mut());
            }
        }
    }
}
