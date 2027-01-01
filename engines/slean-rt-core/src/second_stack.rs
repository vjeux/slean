//! spec 015 FR90: evaluations on a stack of their own, which an error can leave for good.
//!
//! Stock Lean's interpreter throws a C++ exception, which passes the frames of the compiled code it was called
//! from and is caught where the evaluation was asked for. A release of slean does not unwind (spec 010
//! DEC-4). So an evaluation that stock catches errors of runs on a second stack of its thread ([`evaluate`]).
//! An error that meets compiled code there goes back to the first stack ([`leave`]), and the second one stays
//! as it is, its frames never run again: nothing on it drops. What its calls changed for their extent is
//! put back first (`slean_base::scoped`).
//!
//! On Windows, whose system checks a thread's stack pointer against its own record, the second stack is a fiber's. Where the system counts
//! memory that is only reserved there's none: evaluations run on the thread's stack, and such an error ends the module's run.

use crate::session::SessionLocal;
use core::cell::{Cell, RefCell};
use core::ptr::null_mut;
use imp::Stack;
use slean_base::scoped::{Noted, PutBack};
use slean_base::sync::Mutex;

#[cfg(windows)]
#[path = "second_stack/windows.rs"]
mod imp;

/// An evaluation that runs, on the stack below it.
struct Running {
    /// Where the first stack stands, by which [`imp::back`] returns there.
    at: Cell<*mut u8>,
    /// The stack it runs on; none where there is none for it.
    on: Option<(usize, usize)>,
    noted: Cell<Option<(PutBack, Noted)>>,
    /// What the thread held where it began: locks of slean's, and what others wait for unseen.
    held: u32,
    unseen: u32,
    /// Where the second stack ended when it was left.
    left_at: Cell<usize>,
    /// [`tries`]
    is_a_try: bool,
}

thread_local! {
    /// The evaluation this thread runs, the innermost.
    static INNERMOST: Cell<*const Running> = const { Cell::new(core::ptr::null()) };
    /// The second stacks this thread has and uses for none now.
    static FREE: RefCell<Vec<Stack>> = const { RefCell::new(Vec::new()) };
}

/// The stacks that errors left, for as long as something of their session may refer to them.
static LEFT: SessionLocal<Mutex<Vec<Stack>>> = SessionLocal::new();

/// What the runtime keeps of a thread for the extent of calls, noted before an evaluation.
fn note() -> PutBack {
    let session = crate::session::bound_session_id();
    PutBack::all([
        // (nothing binds another session in the middle of one)
        PutBack::only_if(move || session == crate::session::bound_session_id()),
        crate::runs::noted::note(),
        crate::task::note(),
        crate::task_context::note(),
        crate::task_reads::note(),
        crate::observe::note(),
        crate::panics::note(),
        crate::time_task::note(),
        crate::io::note(),
        crate::object::note_taken(),
    ])
}

/// Whether the calling thread runs an evaluation that may be left.
pub(crate) fn evaluates() -> bool {
    !INNERMOST.get().is_null()
}

/// spec 010 FR124: the calling thread, which has nothing to do for now, lets go of its second stacks, each with all that the deepest evaluation on it took.
/// (One that it runs on isn't among them.)
pub(crate) fn give_back() {
    drop(FREE.take());
}

/// Runs `f` on a second stack of this thread: what it returns, or `None` when [`leave`] left it. A panic
/// goes on on this stack.
pub fn evaluate<R>(f: impl FnOnce() -> R) -> Option<R> {
    runs(false, f)
}

/// `f`, which looks for something ahead of whoever may need it: `None` where it was given up ([`gives_up_a_try`]), or where it couldn't be, for want of a second stack. Nobody hears why: perhaps
/// nobody needs it, and who does comes to the same himself.
pub fn tries<R>(f: impl FnOnce() -> R) -> Option<R> {
    runs(true, f)
}

/// Gives up what this thread only tries, if that's so: then this doesn't return. (It does where the thread holds what others wait for: [`leave`].)
pub fn gives_up_a_try() {
    // SAFETY: the innermost evaluation's, on this thread's stack until its `evaluate` returns.
    if unsafe { INNERMOST.get().as_ref() }.is_some_and(|running| running.is_a_try) {
        leave();
    }
}

fn runs<R>(is_a_try: bool, f: impl FnOnce() -> R) -> Option<R> {
    type Out<R> = Option<std::thread::Result<R>>;
    unsafe extern "C-unwind" fn call<F: FnOnce() -> R, R>(data: *mut u8) {
        // SAFETY: `evaluate`'s own local, which outlives this call.
        let (f, out) = unsafe { &mut *data.cast::<(Option<F>, Out<R>)>() };
        let f = f.take().expect("an evaluation runs once");
        *out = Some(std::panic::catch_unwind(core::panic::AssertUnwindSafe(f)));
    }
    fn code<F: FnOnce() -> R, R>(_: &F) -> unsafe extern "C-unwind" fn(*mut u8) {
        call::<F, R>
    }

    let own = imp::own();
    let here = slean_base::stack::here();
    let free = FREE.with_borrow_mut(Vec::pop);
    let stack = free.or_else(|| Stack::new(own.first.max(here) - own.low));
    let running = Running {
        at: Cell::new(null_mut()),
        on: stack.as_ref().map(|s| (s.low, s.top)),
        noted: Cell::new(None),
        held: slean_base::sync::held(),
        unseen: slean_base::sync::unseen_held(),
        left_at: Cell::new(0),
        is_a_try,
    };
    let its = |r: std::thread::Result<R>| r.unwrap_or_else(|p| std::panic::resume_unwind(p));
    let Some(stack) = stack else {
        if is_a_try {
            return None;
        }
        // `f` runs here, and an error can't leave it
        let outer = INNERMOST.replace(&running);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(f));
        INNERMOST.set(outer);
        return Some(its(r));
    };
    running
        .noted
        .set(Some((note(), slean_base::scoped::note())));
    let code = code::<_, R>(&f);
    let mut data: (_, Out<R>) = (Some(f), None);
    // As deep as on one stack: what is left of this one, which may be a second one itself, is what the other has.
    let before = slean_base::stack::moved(here, stack.top);
    let outer = INNERMOST.replace(&running);
    // SAFETY: `stack` is this call's alone; `data` and `running` outlive it.
    let returned = unsafe {
        imp::enter(
            &stack,
            own,
            code,
            (&raw mut data).cast(),
            running.at.as_ptr(),
        )
    };
    INNERMOST.set(outer);
    slean_base::stack::back(before);
    if !returned {
        let mut stack = stack;
        stack.keep_above(running.left_at.get());
        if crate::session::bound() {
            LEFT.get()
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .push(stack);
        } else {
            core::mem::forget(stack);
        }
        return None;
    }
    FREE.with_borrow_mut(|free| free.push(stack));
    Some(its(data.1.expect("the evaluation returned")))
}

/// Leaves the innermost evaluation of this thread for good, whose [`evaluate`] then returns `None`. Returns
/// `false` where that isn't safe: the thread holds a lock that it didn't hold when the evaluation began,
/// lends its frames to other threads, or changed something that can't be put back; or where
/// it runs none.
pub fn leave() -> bool {
    let running = INNERMOST.get();
    // SAFETY: the innermost evaluation's, on this thread's stack until its `evaluate` returns.
    let Some(running) = (unsafe { running.as_ref() }) else {
        return false;
    };
    let Some((low, top)) = running.on else {
        return false;
    };
    let lends = slean_base::sync::lent_above().is_some_and(|at| (low..top).contains(&at));
    let holds = slean_base::sync::held() != running.held
        || slean_base::sync::unseen_held() != running.unseen
        || crate::alloc::locked_here();
    if holds || lends {
        return false;
    }
    // (innermost first: what its calls had to do at their end, then the threads' state)
    let noted = running.noted.take();
    if !noted.is_some_and(|(runtime, others)| others.put_back(runtime)) {
        return false;
    }
    running.left_at.set(slean_base::stack::here());
    // SAFETY: `evaluate`'s call of `enter` runs, further up on the first stack; the frames below it, all
    // on the second one, never run again.
    unsafe { imp::back(running.at.get()) }
}

/// On unix a second stack is a mapping of our own, and a few instructions go from one to the other.
#[cfg(unix)]
mod imp {
    use crate::stack_overflow::Stack as Noted;
    use core::ptr::null_mut;
    use slean_base::sync::OnceLock;

    /// Runs `f(data)` on the stack that ends at `top`: 0 once `f` has returned. `saved` gets this
    /// stack's pointer, by which [`back_to`] returns from this call instead, with 1.
    ///
    /// # Safety
    /// `top` is the end of a writable stack that nothing uses, a multiple of 16, and `saved` valid for a write.
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    unsafe extern "C-unwind" fn switch(
        top: *mut u8,
        f: unsafe extern "C-unwind" fn(*mut u8),
        data: *mut u8,
        saved: *mut *mut u8,
    ) -> usize {
        // (the call frame information lets a backtrace go on from the second stack to this one)
        core::arch::naked_asm!(
            ".cfi_startproc",
            "push rbp",
            ".cfi_def_cfa_offset 16",
            ".cfi_offset rbp, -16",
            "mov rbp, rsp",
            ".cfi_def_cfa_register rbp",
            "push rbx",
            "push r12",
            "push r13",
            "push r14",
            "push r15",
            ".cfi_offset rbx, -24",
            ".cfi_offset r12, -32",
            ".cfi_offset r13, -40",
            ".cfi_offset r14, -48",
            ".cfi_offset r15, -56",
            "mov [rcx], rsp",
            "mov r12, rsp",
            "mov rsp, rdi",
            "mov rdi, rdx",
            "call rsi",
            "mov rsp, r12",
            "xor eax, eax",
            "pop r15",
            "pop r14",
            "pop r13",
            "pop r12",
            "pop rbx",
            "pop rbp",
            ".cfi_def_cfa rsp, 8",
            "ret",
            ".cfi_endproc",
        )
    }

    /// Returns, with 1, from the call of [`switch`] that saved `at`.
    ///
    /// # Safety
    /// That call has not returned, and nothing on the stack it switched to runs again.
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    unsafe extern "C" fn back_to(at: *mut u8) -> ! {
        core::arch::naked_asm!(
            "mov rsp, rdi",
            "mov eax, 1",
            "pop r15",
            "pop r14",
            "pop r13",
            "pop r12",
            "pop rbx",
            "pop rbp",
            "ret",
        )
    }

    /// As the one for x86-64.
    ///
    /// # Safety
    /// `top` is the end of a writable stack that nothing uses, a multiple of 16, and `saved` valid for a write.
    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    unsafe extern "C-unwind" fn switch(
        top: *mut u8,
        f: unsafe extern "C-unwind" fn(*mut u8),
        data: *mut u8,
        saved: *mut *mut u8,
    ) -> usize {
        core::arch::naked_asm!(
            ".cfi_startproc",
            "stp x29, x30, [sp, #-160]!",
            ".cfi_def_cfa_offset 160",
            ".cfi_offset x29, -160",
            ".cfi_offset x30, -152",
            "mov x29, sp",
            ".cfi_def_cfa_register x29",
            "stp x19, x20, [sp, #16]",
            "stp x21, x22, [sp, #32]",
            "stp x23, x24, [sp, #48]",
            "stp x25, x26, [sp, #64]",
            "stp x27, x28, [sp, #80]",
            "stp d8, d9, [sp, #96]",
            "stp d10, d11, [sp, #112]",
            "stp d12, d13, [sp, #128]",
            "stp d14, d15, [sp, #144]",
            ".cfi_offset x19, -144",
            ".cfi_offset x20, -136",
            "mov x19, sp",
            "str x19, [x3]",
            "mov sp, x0",
            "mov x0, x2",
            "blr x1",
            "mov sp, x19",
            "mov x0, #0",
            "ldp x19, x20, [sp, #16]",
            "ldp x21, x22, [sp, #32]",
            "ldp x23, x24, [sp, #48]",
            "ldp x25, x26, [sp, #64]",
            "ldp x27, x28, [sp, #80]",
            "ldp d8, d9, [sp, #96]",
            "ldp d10, d11, [sp, #112]",
            "ldp d12, d13, [sp, #128]",
            "ldp d14, d15, [sp, #144]",
            "ldp x29, x30, [sp], #160",
            ".cfi_def_cfa sp, 0",
            "ret",
            ".cfi_endproc",
        )
    }

    /// As the one for x86-64.
    ///
    /// # Safety
    /// That call has not returned, and nothing on the stack it switched to runs again.
    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    unsafe extern "C" fn back_to(at: *mut u8) -> ! {
        core::arch::naked_asm!(
            "mov sp, x0",
            "mov x0, #1",
            "ldp x19, x20, [sp, #16]",
            "ldp x21, x22, [sp, #32]",
            "ldp x23, x24, [sp, #48]",
            "ldp x25, x26, [sp, #64]",
            "ldp x27, x28, [sp, #80]",
            "ldp d8, d9, [sp, #96]",
            "ldp d10, d11, [sp, #112]",
            "ldp d12, d13, [sp, #128]",
            "ldp d14, d15, [sp, #144]",
            "ldp x29, x30, [sp], #160",
            "ret",
        )
    }

    /// A stack mapped for evaluations: its pages take memory once they are used. The lowest one is
    /// never accessible.
    pub(super) struct Stack {
        pub(super) low: usize,
        pub(super) top: usize,
    }

    /// Whether a stack counts in full as soon as it is mapped: under a limit on the address space (`ulimit -v`), or
    /// where the system promises no more memory than it has (`vm.overcommit_memory` is 2). A second one for
    /// each thread would take the room that the next thread or import needs there.
    fn reservations_count() -> bool {
        static COUNT: OnceLock<bool> = OnceLock::new();
        *COUNT.get_or_init(|| {
            // SAFETY: `getrlimit` fills the local structure.
            let limited = unsafe {
                let mut limit: libc::rlimit = core::mem::zeroed();
                libc::getrlimit(libc::RLIMIT_AS, &mut limit) == 0
                    && limit.rlim_cur != libc::RLIM_INFINITY
            };
            let how = std::fs::read("/proc/sys/vm/overcommit_memory").unwrap_or_default();
            limited || how.starts_with(b"2")
        })
    }

    fn page() -> usize {
        // SAFETY: `sysconf` has no preconditions.
        unsafe { libc::sysconf(libc::_SC_PAGESIZE) as usize }
    }

    impl Stack {
        /// One of `size` bytes, if the system gives it for nothing.
        pub(super) fn new(size: usize) -> Option<Stack> {
            if reservations_count() {
                return None;
            }
            let guard = page();
            let size = size.next_multiple_of(guard) + guard;
            let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE;
            // SAFETY: a fresh private mapping, its lowest page then made inaccessible.
            unsafe {
                let p = libc::mmap(
                    null_mut(),
                    size,
                    libc::PROT_READ | libc::PROT_WRITE,
                    flags,
                    -1,
                    0,
                );
                if p == libc::MAP_FAILED {
                    return None;
                }
                if libc::mprotect(p, guard, libc::PROT_NONE) != 0 {
                    libc::munmap(p, size);
                    return None;
                }
                Some(Stack {
                    low: p as usize + guard,
                    top: p as usize + size,
                })
            }
        }

        /// Gives back what lies below `at`, which no frame uses, and the page that guards it.
        pub(super) fn keep_above(&mut self, at: usize) {
            let to = at.saturating_sub(BELOW) / page() * page();
            if to > self.low {
                let from = self.low - page();
                // SAFETY: whole pages of the mapping below every frame on it.
                unsafe { libc::munmap(from as *mut _, to - from) };
                self.low = to + page();
            }
        }
    }

    /// How much is kept below the last frame of a stack that was left: more than the red zone.
    const BELOW: usize = 4096;

    impl Drop for Stack {
        fn drop(&mut self) {
            let from = self.low - page();
            // SAFETY: the mapping, or what is left of it, on which nothing runs and which nothing refers to.
            unsafe { libc::munmap(from as *mut _, self.top - from) };
        }
    }

    /// The calling thread's own stack: its lowest address, and one near its first frame.
    pub(super) type Own = Noted;

    pub(super) fn own() -> Own {
        crate::stack_overflow::noted_stack()
    }

    /// Runs `f(data)` on `stack`, and says whether it has returned: it hasn't where [`back`] came from there with what `saved` got.
    ///
    /// # Safety
    /// Nothing uses `stack`, and `saved` is valid for a write until this returns.
    pub(super) unsafe fn enter(
        stack: &Stack,
        own: Own,
        f: unsafe extern "C-unwind" fn(*mut u8),
        data: *mut u8,
        saved: *mut *mut u8,
    ) -> bool {
        crate::stack_overflow::set_noted_stack(Noted {
            low: stack.low,
            said: true,
            first: stack.top,
        });
        // SAFETY: the caller's contract.
        let left = unsafe { switch(stack.top as *mut u8, f, data, saved) };
        crate::stack_overflow::set_noted_stack(own);
        left == 0
    }

    /// Goes back to the call of [`enter`] that saved `at`.
    ///
    /// # Safety
    /// That call has not returned, and nothing on the stack that it went to runs again.
    pub(super) unsafe fn back(at: *mut u8) -> ! {
        // SAFETY: the caller's contract.
        unsafe { back_to(at) }
    }
}
